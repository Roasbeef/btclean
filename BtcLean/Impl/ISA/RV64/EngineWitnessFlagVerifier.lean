import BtcLean.Impl.ISA.RV64.EngineWitnessFlagCheckSig
import BtcLean.Impl.ISA.Spend.CheckSigFlags

/-!
  # The flagged RV64 call to newBaseSigVerifier

  CHECKSIG removes the public key and signature through two linked
  nipN invocations. The engine still contains the original non-policy
  flags and nil witness state. The actual length test and both clear
  loops reach the constructor call with the original two slices.

  Checked claims:
  * The legacy call permits an empty key when the signature is nonempty.
  * Both pops preserve the selected engine before the signature length test.
  * Both received pointers address exactly the selected scriptSig bytes.
  * The constructor code, thread guard and original fields remain available.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m left right : Memory} {s z a : State} {flags : Script.Flags}

/-- The checked legacy call reaches the mapped verifier with the same
signature, public key, goroutine guard and constructor arguments. -/
structure VerifierCall (m : Memory) (flags : Script.Flags) (i : Nat) (sig : List UInt8)
    (signature key : Script.Token) (a t : State) : Prop where
  /-- Both linked pops and the verifier call use the reached CHECKSIG invocation. -/
  path : BaseVerifier sig signature key a t
  /-- The key and signature bytes are at the two actual argument pointers. -/
  contents : (∀ j (hj : j < key.data.length), t.mem (t.regs 10 + word j) = key.data[j].toBitVec) ∧
    ∀ j (hj : j < signature.data.length), t.mem (t.regs 13 + word j) = signature.data[j].toBitVec
  /-- The reached address has its protected executable text. -/
  loaded : Loaded live old t.mem btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier
    (TextAccess permissions btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size)
  /-- The original thread guard is available to the callee. -/
  guard : readLE t.mem (0x6000 + 16) 8 = 0x7000
  /-- The engine retains its original constructor fields. -/
  fields : ConstructorView m t.mem flags i
  /-- All live caller memory outside the allocated frame remains intact. -/
  kept : Core.Heap.Preserved live old 296 m t.mem

/-- The original verifier layout contains all nine linked signature methods. -/
theorem verifierText {pk : List UInt8}
    (ok : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments)) :
    Segment.Installed m verifierImages := by
  apply ok.subset (by decide +kernel)
  intro seg mem
  have seen : seg ∈ verifierSegments := by
    rw [verifierSegments, List.mem_insertionSort, List.mem_append]
    exact Or.inr (List.mem_append.mpr (.inl mem))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

/-- The two linked pops preserve the selected engine fields before
the handler tests the signature length. -/
theorem ReachedCheckSig.popAndView
    (check : ReachedCheckSig m flags i sig hash signature key s z left right a)
    (seen : ConstructorView m a.mem flags i) :
    ∃ u, CheckSigPopped sig signature key a u ∧ ConstructorView m u.mem flags i := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  obtain ⟨_, first⟩ := call.removeKey check.loaded
  obtain ⟨u, pops⟩ := first.removeSignatureFrom call check.loaded
  refine ⟨u, pops, ?_⟩
  apply seen.after
  intro addr n read
  have fixed : FixedRead (window 0) (window 1) addr n := .inl read
  exact pops.read (fixed.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))) fixed.away.2.2.1

/-- The linked pops select the legacy verifier for a nonempty
signature. The public key slice can be empty. -/
theorem ReachedCheckSig.invokeSignature
    (check : ReachedCheckSig m flags i sig hash signature key s z left right a)
    (seen : ConstructorView m a.mem flags i)
    (ok : Segment.Installed m (SplitFixture.parts i count sig (Script.payToPubKeyHashScript hash)
      verifierSegments))
    (sizeSig : 0 < signature.data.length ∧ signature.data.length ≤ 520) :
    ∃ t, VerifierCall m flags i sig signature key a t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  obtain ⟨_, pops, after⟩ := check.popAndView seen
  obtain ⟨_, ready⟩ := pops.selectSignatureWith check.loaded sizeSig after.witness
    after.argument
    (btcdFlagArgument_legacy flags).1 after.taproot
  obtain ⟨t, run⟩ := pops.invokeReady check.loaded ready after.witness
  have kept := run.keptFrom call
  refine ⟨t, run, run.contentsFrom call, (verifierCode (verifierText ok) 7 rfl).after kept,
    (run.read (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans check.loaded.guard, ?_, kept⟩
  apply seen.after
  intro addr n read
  have fixed : FixedRead (window 0) (window 1) addr n := .inl read
  exact run.read (fixed.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))) fixed.away.2.2.1

/-- For every consensus word the linked pops and the checked bit test
select the legacy constructor with both original argument slices. -/
theorem ReachedCheckSig.invoke
    (check : ReachedCheckSig m flags i sig hash signature key s z left right a)
    (seen : ConstructorView m a.mem flags i)
    (ok : Segment.Installed m (SplitFixture.parts i count sig (Script.payToPubKeyHashScript hash)
      verifierSegments))
    (seq : PushSequence sig [signature, key]) :
    ∃ t, VerifierCall m flags i sig signature key a t :=
  check.invokeSignature seen ok (seq.bounds signature (by simp))

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
