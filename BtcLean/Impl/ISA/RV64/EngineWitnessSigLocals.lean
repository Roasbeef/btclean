import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierClassified
import BtcLean.Impl.ISA.RV64.ExecuteSigLeave

/-!
  # RV64 CHECKSIG caller locals through both removals

  Checked claims:
  * After the two indexed removals the main stack is empty.
  * The dispatcher link survives even though the spill area spans it.
  * The signature stores and the two clears stay inside the opcode frame.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

/-- The original caller's link survives all prologue stores, both
indexed removals and the key-header spills. -/
theorem CheckSigPopped.dispatch (pops : CheckSigPopped sig signature key a t) :
    readLE t.mem (dispatchBase old) 8 = readLE a.mem (dispatchBase old) 8 := by
  rw [pops.result.2.2.2.1]
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [afterSignature, nippedAt, beforeSignature, keySaved, afterKey, checkFrame, checkSpills,
      DisjointRead.read_store]

/-- The last removal stores the empty depth at the engine's live
stack header. -/
theorem CheckSigPopped.emptyDepth (pops : CheckSigPopped sig signature key a t) :
    readLE t.mem (window 0 + 296) 8 = 0 := by
  rw [pops.result.2.2.2.1, afterSignature, nippedAt, ← show window 0 + 288 + 8 =
    window 0 + 296 from rfl, Scan.read_eight]
  rfl

/-- The scratch and local object copies stop at SP+1024 in the
CHECKSIG frame, short of the dispatcher link. -/
def SigLocals (m heap : Memory) : Prop :=
  Framed m heap 0x7000 (issueScratch + 1024)

/-- A local frame contained within the scratch and verifier region
preserves every read outside that region. -/
theorem SigLocals.frame {x : Word} {n : Nat} (frame : Framed m heap x n)
    (low : 0x7000 ≤ x.toNat) (high : x.toNat + n ≤ 0x7000 + (issueScratch + 1024)) :
    SigLocals m heap := by
  intro a k gap
  have sub := gap.storeField (x.toNat - 0x7000) n (by omega)
  have eq : (0x7000 : Word) + BitVec.ofNat 64 (x.toNat - 0x7000) = x := by
    change word 0x7000 + word (x.toNat - 0x7000) = x
    simp only [word, ← BitVec.ofNat_add, Nat.add_sub_of_le low, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  exact frame _ _ (eq ▸ sub)

/-- Successive bounded local changes still fit in the same opcode frame. -/
theorem SigLocals.trans {last : Memory} (h : SigLocals m heap) (k : SigLocals heap last) :
    SigLocals m last :=
  fun x n gap => (k x n gap).trans (h x n gap)

/-- The constructor entry preserves the empty stack and the
active caller fields through the handler's two object clears. -/
theorem BaseVerifier.locals (run : BaseVerifier sig signature key a t) :
    ∃ s, CheckSigPopped sig signature key a s ∧ SigLocals s.mem t.mem := by
  obtain ⟨s, u, v, pops, ready, init, _, mem⟩ := run.path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, saved⟩ := ready
  refine ⟨s, pops, ?_⟩
  rw [mem]
  refine SigLocals.trans (heap := u.mem) ?_ (.frame init.2.2.2 (by decide) (by decide))
  rw [saved, savedSignature]
  exact .frame (signatureSaved_framed _ _ _ _ _) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
