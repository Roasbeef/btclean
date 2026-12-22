import BtcLean.Impl.ISA.RV64.EvalZeroPushed
import BtcLean.Impl.ISA.RV64.VerifyInitialUnlock

/-!
  # Returning an encoded empty signature to RV64 VerifyScript

  The represented script may use OP_0 or an explicit zero length.
  The verifier passes the original bytes and flags to the interpreter.

  Checked claims:
  * The first checked return satisfies the same verifier frame, stack
    and independent evaluation result for all four encodings.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live frames kept bounded)
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {sig pk : List UInt8} {op : UInt8} {key : Script.Token}

/-- The unlocking EvalScript call returns to VerifyScript with the
original key and a null signature under every consensus flag word. -/
theorem unlockZero (flags : Flags) (seq : Spend.ZeroSignaturePush sig op key)
    (small : pk.length ≤ 10000) :
    ∃ t, NullUnlocked flags sig pk key t := by
  obtain ⟨firstOp, tail, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos seq.nonempty)
  have size := seq.length.trans (by decide : 530 ≤ 3840)
  let r := registers flags
  have obj := loaded (sig := firstOp :: tail) small
  have env := environment (sig := firstOp :: tail) small
  have heap := resources flags (firstOp :: tail) small
  have space : child sp = low + 144 := rfl
  obtain ⟨_, off, minimal, _⟩ := masks flags
  obtain ⟨_, sigRead, sigSpan⟩ := sigRangeInPage size
  obtain ⟨s, path, call, chosen, intact⟩ := reachSigWithWitness (r := r)
    obj frames env VerifySequencePool.fills (ready small) rfl off
  have fields : Fields sp (r 15) s.regs :=
    ⟨.inl call.2.2.2.2.2.2.2.1, call.2.2.2.2.2.2.2.2.1⟩
  have setup := setupReadsAt (r := r) obj frames env minimal (unlockingInPage small size)
    space (away (by decide)) sigRead (kept (by decide)) sigSpan (kept (by decide +kernel))
    (kept (by decide +kernel)) heap (tables small) (fun _ _ => library small _)
    seq.readAll (size.trans (by decide)) call (by decide) fields intact
  have target := call.1
  rw [eval_location] at target
  change s.pc = coreRV64EvalScriptBase at target
  have first : (⟨coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  obtain ⟨back, run, before, t, trace, ret, step, post⟩ :=
    Eval.Payload.Initial.returns_zeroSignature bounded setup seq
  rw [first] at run
  have effects : Eval.Numeric.Effects live s.regs low (child sp) s.mem t.mem := by
    intro a n span gap
    apply post.2.2.2.2.2.2 a n span
    rw [Eval.Numeric.readerBase space]
    exact gap.storeField 32 112 (by decide)
  have frame := unlockFrame (r := r) (t := t) (bias := 0) env heap.frame.1 space call chosen intact
    post.1 post.2.1 post.2.2.1 effects
  obtain ⟨_, _, _, fits, header, ⟨entries, backed, slots⟩, _⟩ := post
  rw [call.2.2.1] at header
  exact ⟨t, ⟨s, back, before, path, call, run, trace, ret, step⟩, seq.eval flags, frame,
    by simp, fits, header, slots, backed, entries⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
