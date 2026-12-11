import Stele.DiffTest.Harness
import LeanSphincs.Call

/-!
# LeanSphincs: the bytecode against the model, on test vectors

```
lake env lean --run LeanSphincs/VectorTest.lean [file]
```

Each case is a message to the contract. The bytecode is run in evmlean (`runTrace`, the loop of
`Ξ`) and the model says what the call does (`Call.call`); the case passes when the two agree and
agree with the outcome the case states:

* `true`, `false`: the EVM run succeeds, returns `Call.output` of that bool and leaves the
  accounts as they were; the model's answer is that bool;
* `revert`: the EVM run reverts; the model's answer is `none`.

`file` (default `LeanSphincs/vectors/cases.txt`) has a case per line,
`<label> <outcome> <value> <static> <calldata hex>`, written by `vectors/select_vectors.py`: the
vectors of upstream's Solidity tests, and calls derived from one of them.

The bytecode is read from `LeanSphincs/runtime.hex`, the file `Bytecode.lean` is generated from
(`scaffold.py check` compares the two): the interpreter overflows its stack on the 11,535-byte
literal of `Bytecode.lean`.

This is evidence for the statement of `BytecodeModel.lean`, not a proof of it. The exit status
is nonzero when a case fails.
-/

open Stele.DiffTest Stele.Interp Ethereum Ethereum.EVM

namespace LeanSphincs.VectorTest

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def parseHex (s : String) : Option ByteArray := Id.run do
  if s == "-" then return some ByteArray.empty
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then return none
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [:cs.size / 2] do
    match hexDigit? cs[2 * i]!, hexDigit? cs[2 * i + 1]! with
    | some hi, some lo => out := out.push (UInt8.ofNat (16 * hi + lo))
    | _, _ => return none
  return some out

structure Case where
  label : String
  /-- `some b`: the call returns `b`; `none`: it reverts -/
  outcome : Option Bool
  value : Nat
  static : Bool
  calldata : ByteArray

def parseLine (line : String) : Except String Case :=
  match line.splitOn " " with
  | [label, outcome, value, static, hex] =>
      match parseHex hex, value.toNat?, static.toNat? with
      | some calldata, some value, some static =>
          let mk := fun outcome => Except.ok { label, outcome, value, static := static != 0, calldata }
          if outcome == "true" then mk (some true)
          else if outcome == "false" then mk (some false)
          else if outcome == "revert" then mk none
          else .error s!"{label}: unknown outcome `{outcome}`"
      | _, _, _ => .error s!"{label}: malformed"
  | _ => .error s!"expected `<label> <outcome> <value> <static> <calldata hex>`: {line.take 60}"

def self : EVM.Address := EVM.address 0x1000
def caller : EVM.Address := EVM.address 0x2000
def gas : Nat := 3000000

/-- The contract, with runtime code `code`, and a funded caller. -/
def world (code : ByteArray) : AccountMap :=
  ((∅ : AccountMap).insert self
    { (default : Account) with code := code, balance := UInt256.ofNat (10 ^ 18) }).insert
    caller { (default : Account) with balance := UInt256.ofNat (10 ^ 20) }

/-- The message of a case, run in evmlean from `world` after the transfer of its value. -/
def evm (code : ByteArray) (c : Case) :
    AccountMap × Except ExecutionException (ExecutionResult EVM.State) :=
  let σ := transferValue (world code) caller self c.value
  let I : ExecutionEnv :=
    { (default : ExecutionEnv) with
        codeOwner := self, source := caller, sender := caller, weiValue := UInt256.ofNat c.value,
        calldata := c.calldata, code := code, gasPrice := 1, perm := !c.static }
  (σ, (runTrace .cancun (initialState σ σ (.ofNat gas) default I) (gas + 1)).result)

def showOutcome : Option Bool → String
  | some b => s!"returns {b}"
  | none => "reverts"

/-- `none` when the case passes, or what differs. -/
def check (code : ByteArray) (c : Case) : Option String :=
  let model := Call.call c.value c.calldata
  if model != c.outcome then
    some s!"the model {showOutcome model}, the case says the call {showOutcome c.outcome}"
  else
    let (σ, result) := evm code c
    match result, model with
    | .ok (.success s out), some b =>
        if out.data != (Call.output b).data then some s!"the EVM returns other data than `{b}`: {out.data}"
        else if s.accountMap != σ then some "the EVM changes the accounts"
        else none
    | .ok (.revert _ _), none => none
    | .ok (.success _ out), none => some s!"the model reverts, the EVM returns {out.data}"
    | .ok (.revert _ _), some b => some s!"the model returns {b}, the EVM reverts"
    | .error e, _ => some s!"the EVM stops with {repr e}"

def main (args : List String) : IO UInt32 := do
  let file := args.headD "LeanSphincs/vectors/cases.txt"
  let lines := (← IO.FS.lines file).toList.filter (· != "")
  let some code := parseHex (← IO.FS.readFile "LeanSphincs/runtime.hex").trimAscii.toString
    | IO.println "FAIL LeanSphincs/runtime.hex is not hex"; return 1
  if code.size != 11535 then
    IO.println s!"FAIL LeanSphincs/runtime.hex has {code.size} bytes"; return 1
  let mut returned := 0
  let mut reverted := 0
  let mut failed := 0
  for line in lines do
    match parseLine line with
    | .error why =>
        IO.println s!"FAIL {why}"
        failed := failed + 1
    | .ok c =>
        match check code c with
        | some why =>
            IO.println s!"FAIL {c.label}: {why}"
            failed := failed + 1
        | none =>
            match c.outcome with
            | some true => returned := returned + 1
            | _ => reverted := reverted + (if c.outcome.isNone then 1 else 0)
  IO.println s!"LeanSphincs vectors ({file}): {lines.length} cases, {lines.length - failed} pass \
    ({returned} return true, {lines.length - failed - returned - reverted} return false, \
    {reverted} revert), {failed} fail"
  return if failed == 0 then 0 else 1

end LeanSphincs.VectorTest

def main (args : List String) : IO UInt32 := LeanSphincs.VectorTest.main args
