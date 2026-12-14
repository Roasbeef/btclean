import BtcLean.Impl.ISA.RV64.ExecuteCheckSigBase
import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigLegacy

/-!
  # The linked RV64 base verifier setup

  Checked claims:
  * Both 288-byte clear paths preserve the key and signature.
  * The intervening witness test uses the reached engine's field.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {m heap : Memory} {z a s t u v w out : State} {x : Word} {n : Nat}

open BtcLean.Impl.ISA.Scan (Framed)

/-- The linked handler cleared both reserved objects. It reaches
the argument reload with the signature registers and engine intact. -/
def Prepared (s t : State) : Prop :=
  CheckedTrace permissions s t ∧ t.pc = btcdRV64OpcodeCheckSigBase + 1712 ∧
  SignatureRegs s.regs t.regs ∧ Framed s.mem t.mem (checkSigSP + 432) 592

/-- The same 56-byte loop and tail occur at two offsets. The second
loop is reached by checking the actual nil witness pointer again. -/
theorem LegacyReady.prepare (ready : LegacyReady s t)
    (program : readLE s.mem (window 0 + 392) 8 = 0)
    (mapped : Text.Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig t.mem)
    (ex : TextAccess permissions btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size) :
    ∃ u, Prepared t u := by
  obtain ⟨_, start, top, _, engine, _, _, _, beginAt, stop, stores⟩ := ready
  obtain ⟨u, loop, pc, preserved, frame⟩ :=
    clearObject (sp := checkSigSP + 432) mapped ex
      (Or.inl (rfl : btcdRV64OpcodeCheckSigBase + 330 = _))
      (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide) start stop beginAt
  have nil : readLE u.mem (window 0 + 392) 8 = 0 := by
    rw [frame _ _ (separate (by decide) (by decide) (by decide)), stores]
    exact (signatureSaved_framed _ _ _ _ _ _ _
      (separate (by decide) (by decide) (by decide))).trans program
  obtain ⟨v, between, next, fresh, ptr, endAt, same⟩ :=
    nextVerifier (r := u.regs) (loop.mapped mapped ex.2) ex
      (preserved.2.2.1.trans engine) (preserved.1.trans top) ⟨by decide, readable (by decide)⟩ nil
  change u.pc = btcdRV64OpcodeCheckSigBase + 386 at pc
  rw [← pc] at between
  have path : CheckedTrace permissions t v := loop.trans between
  obtain ⟨w, last, after, regs, cleared⟩ :=
    clearObject (sp := checkSigSP + 736) (path.mapped mapped ex.2) ex
      (Or.inr (rfl : btcdRV64OpcodeCheckSigBase + 1656 = _))
      (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide) next endAt ptr
  refine ⟨w, path.trans last, after, (preserved.trans fresh).trans regs, ?_⟩
  intro a k gap
  rw [cleared _ _ (gap.storeField 304 288 (by decide)), same]
  exact frame _ _ (gap.storeField 0 288 (by decide))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
