import BtcLean.Impl.ISA.RV64.EngineWitnessZeroKeyObserved
import BtcLean.Impl.ISA.RV64.EngineWitnessZeroTerminal

/-!
  # The matched RV64 commitment for an empty public key

  The second pop selects the zero-signature path. For nonempty
  signatures DERSIG may select an earlier script error, and otherwise
  the empty key fails at the linked parser.

  Checked claims:
  * Every matched commitment returns either ErrEvalFalse or the
    specific signature encoding error and preserves the live caller.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State)
open Spend SpendImages Tokenizer TokenizerImages
open RV64.NewEngine RV64.Execute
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
      EmptyKeyParserCall m flags i sig signature op t p ∧
      SignatureEncodingFrame m flags i signature p u method ∧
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
    (check : ReachedCheckSig m flags i sig hash signature ⟨op, []⟩ s z left right a)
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
      obtain ⟨out, run, _⟩ := check.zeroExecute seen images ok size
      exact ⟨out, run, .ofEmpty same run⟩
  have sizeSig : 0 < signature.data.length ∧ signature.data.length ≤ 520 := by
    obtain ⟨_, _, _, _, bound, _⟩ := seq
    exact ⟨List.length_pos_iff.mpr empty, bound⟩
  obtain ⟨t, verifier⟩ := check.invokeSignature seen images sizeSig
  obtain ⟨p, parser⟩ := verifier.parseZeroKey check images sizeSig
  obtain ⟨method, u, request⟩ := parser.signatureFrame.encoding
  cases fault : zeroKeyFault flags signature with
  | some reason =>
    obtain ⟨on, _, bad⟩ := zeroKeyFault_eq_some.mp fault
    obtain ⟨v, out, run, returned⟩ := check.derZeroKey verifier parser request on bad images ok
      scratch allocation assignment
    refine ⟨out, ?_, returned.zeroKey same fault⟩
    rw [ZeroKeyChecked, ite_eq_right empty]
    exact ⟨t, p, u, method, verifier, parser, request, by rw [fault]; exact ⟨v, run, returned⟩⟩
  | none =>
    obtain ⟨v, call, der⟩ :=
      request.keyCall parser (fun on => zeroKeyFault_eq_none.mp fault on empty)
    obtain ⟨out, run, _⟩ := call.executeZeroKey request parser verifier check start seq images ok
      size scratch allocation assignment
    refine ⟨out, ?_, .ofFalse same fault run.observed⟩
    rw [ZeroKeyChecked, ite_eq_right empty]
    exact ⟨t, p, u, method, verifier, parser, request, by rw [fault]; exact ⟨v, call, der, run⟩⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
