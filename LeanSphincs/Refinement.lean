import LeanSphincs.SteleDecode
import LeanSphincs.BytecodeModel
import LeanSphincs.Constructor
import LeanSphincs.Selectors
import Reasoning.Dispatch

/-!
# The bytecode refines the Stele specification

`contract_refines`: deployed from `leanSphincsCreationBytecode`, the contract refines
`SteleSpec.contract` (`Spec.lean`), the compact Solidity-like specification, in the sense of EquiVM's
`contractRefinement`: every run of the EVM, at every supported fork, is matched by a run of the
specification with the same outcome (the same return data and accounts on success, a revert on a
revert), or runs out of gas.

The proof goes through the model. `leanSphincsBytecode_model` (`BytecodeModel.lean`) says the
bytecode reverts or returns `Call.call`; here a Stele run is built that does the same:

* dispatch (`dispatch_eq`): a call whose selector is not `verify`'s has no transition;
* decoding (`decode_eq`, `SteleDecode.lean`): the arguments decode where `Call.decode?` accepts them;
* the body (`verify_runs`, `SteleVerify.lean`): it returns `Call.accepts` of them, and reverts on a
  call with value.

The constructor (`ctor_refines`) is `leanSphincsCreation_deploys` matched by the specification's
constructor, which only checks the call value.
-/

open Stele ABI ABI.Solc08Calldata Reasoning.Theory

namespace LeanSphincs.SteleProof

theorem sigStr : transitionSigStr vT = "verify(bytes32,bytes32,bytes32,bytes32,bytes)" := by
  have hn : (transitionSignature vT).name = "verify" := rfl
  rw [transitionSigStr, printSignature, hn, show (transitionSignature vT).paramTypes = [w32, w32, w32, w32, .bytes] from rfl]
  simp [w32, abiToSigStr, elemToSigStr, show Nat.repr 32 = "32" by decide +kernel]

theorem dispatch_eq (cd : ByteArray) :
    selectorDispatchMsg C cd = if (leanSphincsSelBytes 0 == cd.extract 0 4) = true then some vT else none := by
  rw [selectorDispatchMsg_eq_dispatchList, show C.transitions = [vT] from rfl, dispatchList_cons, dispatchList_nil,
    selectorOf, sigStr, verifySelectorFact]

theorem dispatchMsg_eq (cd : ByteArray) : dispatchMsg C cd = selectorDispatchMsg C cd := by
  rw [dispatchMsg_eq_dispatchList C cd, selectorDispatchMsg_eq_dispatchList]

theorem bs_eq (a : ByteArray) : bs a.toList = a := by
  rw [EVM.byteArray_toList_eq_data]; simp [bs]

theorem sel_iff (cd : ByteArray) (h4 : 4 ≤ cd.size) :
    (leanSphincsSelBytes 0 == cd.extract 0 4) = true ↔ Call.bytesAt cd 0 4 = Call.selector := by
  rw [beq_iff_eq]
  have ht : (cd.extract 0 4).toList = Call.bytesAt cd 0 4 := by
    rw [extract_toList, ← readBytes_eq cd 0 4 (by norm_num)]
    simp [solcReadBytes, len_toList]; omega
  have hs : leanSphincsSelBytes 0 = bs Call.selector := rfl
  constructor
  · intro h; rw [← ht, ← h, hs, bs_toList]
  · intro h; rw [hs, ← h, ← ht, bs_eq]

theorem decode?_eq (v : ℕ) (cd : ByteArray) :
    Call.decode? v cd = if decodes cd ∧ Call.bytesAt cd 0 4 = Call.selector ∧ v = 0 then
      some ⟨Call.bytesAt cd 4 32, Call.bytesAt cd 36 32, Call.bytesAt cd 68 32, Call.bytesAt cd 100 32,
        Call.bytesAt cd (Call.wordAt cd 132 + 36) (Call.wordAt cd (Call.wordAt cd 132 + 4))⟩ else none := by
  by_cases hc : decodes cd ∧ Call.bytesAt cd 0 4 = Call.selector ∧ v = 0
  · rw [if_pos hc]; unfold decodes at hc
    obtain ⟨⟨a, b, c, d, e, f⟩, hs, hv⟩ := hc
    simp only [Call.decode?]; rw [if_pos ⟨a, b, hs, hv, c, d, e, f⟩]
  · rw [if_neg hc]; simp only [Call.decode?]; rw [if_neg]
    rintro ⟨a, b, hs, hv, c, d, e, f⟩; exact hc ⟨⟨a, b, c, d, e, f⟩, hs, hv⟩

theorem wei_zero (w : Ethereum.UInt256) : w.toNat = 0 ↔ w = ⟨0⟩ := by
  rcases w with ⟨⟨n, h⟩⟩
  simp [Ethereum.UInt256.toNat]

theorem encode_bool (b : Bool) : encodeReturnValues? [.elem .bool] [.bool b] = some (Call.output b) := by
  unfold encodeReturnValues? encodeABIValues?
  rw [show abiTupleHeadSize? [.elem .bool] = some 32 by simp [abiTupleHeadSize?, isDynamicABIType, staticABIEncodedSize?]]
  simp only [bind, Option.bind]
  unfold encodeABIValuesFrom?
  unfold encodeABIValue?
  simp only [encodeABIWord?, bind, Option.bind, show isDynamicABIType (.elem .bool) = false from rfl]
  unfold encodeABIValuesFrom?
  cases b <;> decide +kernel

theorem revert_of_none {fork : Ethereum.Fork} {σ σ₀ A I} {g : Ethereum.UInt256}
    (hm : match Call.call I.weiValue.toNat I.calldata with
      | some b => ∃ g' A', Ethereum.EVM.Ξ fork σ σ₀ g A I = .ok (.success (σ, g', A') (Call.output b))
      | none => ∃ g' o, Ethereum.EVM.Ξ fork σ σ₀ g A I = .ok (.revert g' o))
    (hc : Call.call I.weiValue.toNat I.calldata = none) :
    ∃ g' o, Ethereum.EVM.Ξ fork σ σ₀ g A I = .ok (.revert g' o) := by
  rw [hc] at hm; exact hm

/-- The EVM state a message starts the specification in. -/
def evm0 (σ σ₀ : Ethereum.AccountMap) (I : Ethereum.ExecutionEnv) (A : Ethereum.Substate) (g : Ethereum.UInt256) :
    EVM.State :=
  { (default : EVM.State) with
      accountMap := σ
      σ₀ := σ₀
      executionEnv := I
      substate := A
      machineState.gasAvailable := .ofUInt256 g }

/-- **Runtime refinement**: the runtime bytecode refines the Stele specification. -/
theorem runtime_refines : runtimeRefinement cfg leanSphincsBytecode C := by
  refine .intro fun fork _ σ σ₀ g A I hcode hsize => ?_
  have hn : I.calldata.size < 2 ^ 256 := hsize
  rcases leanSphincsBytecode_model (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (g := g) hcode hsize with hoog | hm
  · exact .outOfGas hoog
  by_cases hsel : (leanSphincsSelBytes 0 == I.calldata.extract 0 4) = true
  swap
  · have hd : dispatchMsg C I.calldata = none := by rw [dispatchMsg_eq, dispatch_eq, if_neg hsel]
    have hc : Call.call I.weiValue.toNat I.calldata = none := by
      rw [Call.call, decode?_eq, if_neg]; · rfl
      rintro ⟨hdec, hs, -⟩
      exact hsel ((sel_iff _ (by unfold decodes at hdec; omega)).mpr hs)
    obtain ⟨g', o, hr⟩ := revert_of_none hm hc
    exact .execution rfl (.noMatch hd) (.noMatch hr rfl)
  have hd : selectorDispatchMsg C I.calldata = some vT := by rw [dispatch_eq, if_pos hsel]
  have hs := (sel_iff _ (calldata_size_ge_of_selIs I _ rfl hsel)).mp hsel
  by_cases hdec : decodes I.calldata
  swap
  · have hc : Call.call I.weiValue.toNat I.calldata = none := by
      rw [Call.call, decode?_eq, if_neg (fun h ↦ hdec h.1)]; rfl
    obtain ⟨g', o, hr⟩ := revert_of_none hm hc
    exact .execution rfl (.decodingFailed hd (by rw [decode_eq _ hn, if_neg hdec])) (.decodingFailed hr rfl)
  have hD := decode_eq _ hn
  rw [if_pos hdec] at hD
  by_cases hv : I.weiValue = ⟨0⟩
  · have hc := decode?_eq I.weiValue.toNat I.calldata
    rw [if_pos ⟨hdec, hs, (wei_zero _).mpr hv⟩] at hc
    simp only [Call.call, hc, Option.map_some] at hm
    obtain ⟨g', A', hr⟩ := hm
    obtain ⟨s', hb⟩ := verify_runs (fork := fork) (imms := ∅)
      (evm := evm0 σ σ₀ I A g) hv (store I.calldata) _ _ _ _ _
      (bytesAt_length _ _ _) (bytesAt_length _ _ _) (bytesAt_length _ _ _) (bytesAt_length _ _ _)
      (store_P _) (store_root _) (store_m0 _) (store_m1 _) (store_sig _)
    exact .execution rfl (.intro hd rfl hD rfl (ExecFuncBody.execBlockRet hb))
      (.success hr rfl rfl (.abi (.returned rfl (encode_bool _))))
  · have hc : Call.call I.weiValue.toNat I.calldata = none := by
      rw [Call.call, decode?_eq, if_neg (fun h ↦ hv ((wei_zero _).mp h.2.2))]; rfl
    obtain ⟨g', o, hr⟩ := revert_of_none hm hc
    exact .execution rfl (.intro hd rfl hD rfl (bodyReverts_nonPayable hv)) (.revert hr rfl)

theorem deploy_args {initcode : ByteArray} {args : List Value} {d : ByteArray}
    (h : cfg.selfDeployment initcode args = some d) : args = [] ∧ d = initcode ++ ByteArray.empty := by
  have hs : cfg.selfDeployment = genSolidityConstructorDeployment [] := rfl
  rw [hs, genSolidityConstructorDeployment] at h
  cases args with
  | nil =>
      refine ⟨rfl, ?_⟩
      have he : ABI.encodeABIValues? [] [] = some [] := by
        simp [ABI.encodeABIValues?, abiTupleHeadSize?, ABI.encodeABIValuesFrom?]
      simp only [List.map_nil, he, bind, Option.bind] at h
      cases h; rfl
  | cons v vs =>
      have he : ABI.encodeABIValues? [] (v :: vs) = none := by
        simp [ABI.encodeABIValues?, abiTupleHeadSize?, ABI.encodeABIValuesFrom?]
      simp [he] at h

/-- **Constructor refinement**: the creation bytecode deploys `leanSphincsBytecode` as the constructor
of the specification does. -/
theorem ctor_refines :
    typedConstructorRefinement cfg leanSphincsCreationBytecode C (fun _ ↦ leanSphincsBytecode) := by
  intro fork _ σ σ₀ g A I args d hdep hcode _ _
  obtain ⟨rfl, rfl⟩ := deploy_args hdep
  rcases leanSphincsCreation_deploys (fork := fork) (σ := σ) (σ₀ := σ₀) (A := A) (g := g) hcode with hoog | hm
  · exact .outOfGas hoog
  have hC : C.ctor.body = [.require (.binary .eq (.env .callvalue) (.intLit 0))] := rfl
  by_cases hv : I.weiValue = ⟨0⟩
  · rw [if_pos (by rw [hv]; rfl)] at hm
    obtain ⟨g', A', hr⟩ := hm
    refine .execution hr (.intro (evmState := evm0 σ σ₀ I A g) rfl rfl rfl ?_) (.success (steleState := evm0 σ σ₀ I A g)
      (steleFrame := { contract := C, locals := ∅, immutables := initialImmutables C }) rfl rfl rfl rfl)
    rw [hC]
    exact ExecFuncBody.execBlockOK (ExecBlock.consNormal (ExecStmt.requireTrue (evalCallvalueEq_true hv)) ExecBlock.nil)
  · rw [if_neg (by rw [show Ethereum.UInt256.ofNat 0 = ⟨0⟩ from rfl]; exact hv)] at hm
    obtain ⟨g', o, hr⟩ := hm
    refine .execution hr (.intro (evmState := evm0 σ σ₀ I A g) rfl rfl rfl ?_) (.revert rfl rfl)
    rw [hC]
    exact bodyReverts_nonPayable hv

/-- **The contract refines the specification**: deployed from `leanSphincsCreationBytecode`, the
contract behaves as `SteleSpec.contract`, its constructor and its `verify`. -/
theorem contract_refines : contractRefinement SteleSpec.config leanSphincsCreationBytecode SteleSpec.contract :=
  contractRefinement.of_constant ctor_refines runtime_refines

end LeanSphincs.SteleProof
