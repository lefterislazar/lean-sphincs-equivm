import LeanSphincs.Body

/-!
# The bytecode follows the model

`leanSphincsBytecode_model`: run on any state, with any gas, as a message with calldata `cd` and
call value `v`, the runtime bytecode of `LeanSphincs.sol`

* runs out of gas, or
* reverts, when `Call.call v cd` is `none`: the calldata is not a call of `verify` with its five
  arguments, or the message carries value; or
* returns one word, the `bool` of `Call.call v cd`, and leaves the accounts as they were. That
  `bool` is `leanSphincs.Spec.verify` of upstream's `formal/Scheme/Spec.lean`, over
  Keccak-f[1600], on the key, the message and the signature of the calldata (`Call.accepts`).

The statement is about the EVM (`Ξ`) and the model alone. This file joins the traces of
`Entry.lean` (the dispatch) and `Body.lean` (the function); `Body.lean` relates the EVM's
`KECCAK256` to the model's through `KeccakBridge.lean`.
-/

open Ethereum Ethereum.EVM Reasoning.Theory Reasoning.Reach

variable {fork : Ethereum.Fork}

namespace LeanSphincs

set_option maxRecDepth 2000000

/-- The traces, joined: the run from the first instruction ends in `RETURN` of the model's
verdict or in `REVERT`, as `Call.call` says. -/
theorem leanSphincsBytecode_trace {σ σ₀ A I} (g : Sat256)
    (hcode : I.code = leanSphincsBytecode) (hsize : I.calldata.size < UInt256.size) :
    match Call.call I.weiValue.toNat I.calldata with
    | some b => RDret fork leanSphincsBytecode g (initState σ σ₀ g A I) σ (Call.output b)
    | none => RDrev fork leanSphincsBytecode g (initState σ σ₀ g A I) := by
  have h0 := RD.initState (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (g := g) hcode
  cases hd : Call.decode? I.weiValue.toNat I.calldata with
  | none =>
      simp only [Call.call, hd, Option.map_none]
      exact trace_entry_revert h0 hsize hd
  | some a =>
      simp only [Call.call, hd, Option.map_some]
      obtain ⟨aw, k, C, hb⟩ := trace_entry h0 hsize hd
      exact trace_body hd hb

/-- **The bytecode follows the model.** -/
theorem leanSphincsBytecode_model {σ σ₀ A I} {g : UInt256}
    (hcode : I.code = leanSphincsBytecode) (hsize : I.calldata.size < UInt256.size) :
    Ξ fork σ σ₀ g A I = .error .OutOfGass ∨
      match Call.call I.weiValue.toNat I.calldata with
      | some b => ∃ g' A', Ξ fork σ σ₀ g A I = .ok (.success (σ, g', A') (Call.output b))
      | none => ∃ g' o, Ξ fork σ σ₀ g A I = .ok (.revert g' o) := by
  have h := leanSphincsBytecode_trace (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A)
    (Sat256.ofUInt256 g) hcode hsize
  cases hc : Call.call I.weiValue.toNat I.calldata with
  | some b =>
      rw [hc] at h
      rcases h with hoog | ⟨s, hX, hsacc⟩
      · exact .inl (Xi_error_of_X (g := g) (by rw [← hcode] at hoog; exact hoog))
      · exact .inr ⟨_, _, by
          rw [Xi_success_of_X (g := g) (by rw [← hcode] at hX; exact hX), hsacc]⟩
  | none =>
      rw [hc] at h
      rcases h with hoog | ⟨g', o, hX⟩
      · exact .inl (Xi_error_of_X (g := g) (by rw [← hcode] at hoog; exact hoog))
      · exact .inr ⟨g', o, Xi_revert_of_X (g := g) (by rw [← hcode] at hX; exact hX)⟩

end LeanSphincs
