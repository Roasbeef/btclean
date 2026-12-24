import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyObserved

/-!
  # The x86-64 CHECKSIG decision for an empty key

  A zero-length signature takes the direct false-result path. For a
  nonempty signature the live consensus word controls the encoding
  check before the key parser can run.

  Checked claims:
  * Every matching commitment returns the error selected by the
    signature length and, when enabled, the DER classifier.
  * The returned interface is nonnil and its original caller observes false.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory)
open Spend SpendImages Tokenizer TokenizerImages
open RV64.EngineWitness (Segment old live window)
open X86.NewEngine X86.Execute
open KeyHash

set_option autoImplicit false
set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature : Script.Token} {op : UInt8}
  {m left right scratch allocation assignment : Memory}
  {s z a out : State} {flags : Script.Flags}

/-- The signature length and encoding decision select the concrete
CHECKSIG return path for this parser, engine and scratch memory. -/
def ZeroKeyChecked (m : Memory) (flags : Script.Flags) (i : Nat)
    (sig hash : List UInt8) (signature : Script.Token) (op : UInt8) (a : State)
    (scratch allocation assignment : Memory) (out : State) : Prop :=
  if signature.data = [] then
    ZeroExecute m flags i sig hash signature.opcode ⟨op, []⟩ a out false
  else
    ∃ t p u method,
      VerifierCall m flags i sig signature ⟨op, []⟩ a t ∧
      EmptyKeyEncodingRequest m flags i sig signature op t p u method ∧
      match zeroKeyFault flags signature with
      | some fault => ∃ v, DerExecution m flags i signature method a p u v fault
          scratch allocation assignment out ∧ DerObserved m fault out false
      | none => ∃ v, KeyParserCall m flags i signature ⟨op, []⟩ method p u v ∧
          (flags.derSig = true → ∃ x y,
            DerKey m flags i signature ⟨op, []⟩ method p u x y v) ∧
          EmptyKeyParserReturn m flags i sig hash signature op method a p v
            scratch allocation assignment out

/-- Both empty items return ErrEvalFalse through the checked original epilogue. -/
theorem ZeroKeyObserved.ofEmpty {sigOp : UInt8}
    (same : Hash160.hash160 [] = hash)
    (run : ZeroExecute m flags i sig hash sigOp ⟨op, []⟩ a out false) :
    ZeroKeyObserved m flags hash ⟨sigOp, []⟩ out false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rejected, _⟩ := run
  exact .ofFalse same (by simp [zeroKeyFault]) rejected

/-- A matching commitment and the original two pushes determine one
of the three checked returning paths without a verdict premise. -/
theorem ReachedCheckSig.checkedZeroKey
    (check : ReachedCheckSig m sig hash signature ⟨op, []⟩ s z left right a)
    (start : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (seq : ZeroKeyPush sig signature op)
    (images : Segment.Installed m
      (SplitFixture.parts i count sig (Script.payToPubKeyHashScript hash) verifierSegments))
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) (same : Hash160.hash160 [] = hash)
    (scratch allocation assignment : Memory) :
    ∃ out, ZeroKeyChecked m flags i sig hash signature op a scratch allocation assignment out ∧
      ZeroKeyObserved m flags hash signature out false := by
  have seen := start.view.after check.fixed
  by_cases empty : signature.data = []
  · cases signature with
    | mk opcode data =>
      change data = [] at empty
      subst data
      obtain ⟨out, run, _⟩ := check.zeroExecuteZeroKey seen start seq ok size
      exact ⟨out, run, .ofEmpty same run⟩
  have positive := List.length_pos_iff.mpr empty
  obtain ⟨t, verifier⟩ := check.invokeZeroKey seen ok seq size positive
  obtain ⟨p, parser⟩ := verifier.parseZeroKey images seq positive
  obtain ⟨method, u, request⟩ := parser.encoding
  cases fault : zeroKeyFault flags signature with
  | some reason =>
    obtain ⟨on, _, bad⟩ := zeroKeyFault_eq_some.mp fault
    obtain ⟨v, out, run, returned⟩ := check.derZeroKey verifier request on bad images ok
      scratch allocation assignment
    refine ⟨out, ?_, returned.zeroKey same fault⟩
    rw [ZeroKeyChecked, ite_eq_right empty]
    exact ⟨t, p, u, method, verifier, request, by rw [fault]; exact ⟨v, run, returned⟩⟩
  | none =>
    have allowed := fun on => zeroKeyFault_eq_none.mp fault on empty
    obtain ⟨v, call, der⟩ := request.keyCall verifier allowed
    obtain ⟨out, run, _⟩ := call.executeZeroKey parser verifier check start seq images ok size
      scratch allocation assignment
    refine ⟨out, ?_, .ofFalse same fault run.observed⟩
    rw [ZeroKeyChecked, ite_eq_right empty]
    exact ⟨t, p, u, method, verifier, request, by rw [fault]; exact ⟨v, call, der, run⟩⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
