import BtcLean.Impl.ISA.RV64.VerifyKeyHashTrueDepth
import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseExit

/-!
  # Returning the true result from RV64 EvalScript

  After CHECKSIG, the cursor equals the end of the locking script.
  The main result stays in the first slot as the original interpreter
  frees its reader and returns to VerifyScript.

  Checked claims:
  * The end test and reader cleanup retire the locking interpreter return.
  * The caller receives the one-byte stack, status zero and success in x10.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open Core.SequencePool (headers payload reader)
open BtcLean.Impl.ISA.TokenizerImages
open VerifySequenceFixture (imageIndex executable)
open VerifySequencePool (respond)
open VerifyWitness (sp)
open Verify (child)
open Eval.Dup (LoopRegs)

variable {a b c d out x y z : State}

open VerifySequenceFixture (readable)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The end of the real locking script and empty condition stack lead
to the regular exit with the original verifier arguments. -/
theorem TrueDepth.advance (h : TrueDepth hash signature key ptr address v z)
    (size : hash.length = 20) :
    ∃ r, Caller r z.mem ∧
      CheckedArrives permissions z (fun a => a.pc = coreRV64EvalScriptBase + 11122 ∧
        a.regs 2 = child sp ∧ a.regs 3 = r 3 ∧ a.regs 4 = r 4 ∧ a.regs 19 = r 16 ∧
        a.mem = z.mem) := by
  have before := h.result.active.preserved (t := ⟨z.pc, z.regs, v.mem⟩) rfl h.kept
  obtain ⟨r, _, _, caller, ⟨top, gp, tp, _, _, err⟩, _, idx, active, last⟩ := before.caller
  obtain ⟨mapped, ex⟩ := h.image.interpreter size
  have depth : readLE z.mem (child sp + 96) 8 = 0 := by
    rw [h.mem, trueStack_read _ (away (by decide)) (away (by decide))
      (away (by decide)) (away (by decide))]
    exact h.result.active.control.2.2.2.1
  have cursor : readLE z.mem (child sp + 208) 8 = 0x10000 + 25 := by
    rw [h.mem, trueStack_read _ (away (by decide)) (away (by decide))
      (away (by decide)) (away (by decide))]
    exact h.result.active.current
  change z.regs 2 = child sp at top
  change z.regs 27 = 0x10000 + 25 at last
  obtain ⟨rs, steps, _, _, same⟩ :=
    Eval.Payload.advancePush (r := z.regs) (regs := z.regs) (suffix := [])
      mapped ex (by rw [top]; exact readable (by decide)) (by rw [top]; decide)
      (fun _ _ => rfl) active idx (by decide)
      (by rw [top, depth]) (by rw [top, cursor, last]; exact ⟨rfl, by decide, by simp⟩)
  rw [← h.pc] at steps
  exact ⟨r, h.mem.symm ▸ caller.change (trueStack_caller _),
    ⟨coreRV64EvalScriptBase + 11122, rs, z.mem⟩, steps, rfl,
    (same 2 (by decide)).trans top, (same 3 (by decide)).trans gp,
    (same 4 (by decide)).trans tp, (same 19 (by decide)).trans err, rfl⟩

/-- The pending reader is unchanged, so the normal exit releases
its original allocation and returns successfully with the saved caller. -/
theorem TrueDepth.exit (h : TrueDepth hash signature key ptr address v z)
    (size : hash.length = 20) :
    ∃ out, NormalExit hash z out := by
  obtain ⟨r, caller, next⟩ := h.advance size
  obtain ⟨_, _, _, _, _, alt, stop, _⟩ := h.result.active.control
  apply caller.normalExit h.image size next
  · rw [h.mem, trueStack_read _ (away (by decide)) (away (by decide))
      (away (by decide)) (away (by decide)), alt]
  · rw [h.mem, trueStack_read _ (away (by decide)) (away (by decide))
      (away (by decide)) (away (by decide)), stop]
  rw [h.mem]
  apply h.result.readerHeader.after
  intro i hi
  apply trueStack_read
  all_goals exact (show DisjointRead _ _ (child sp + 312) 24 from away (by decide)).field i 8 hi

/-- Both operand deletions and the result allocation precede the
checked return of the locking interpreter with one true item. -/
def TrueOutput (hash signature key : List UInt8) (ptr address array : Word)
    (v out : State) : Prop :=
  array = headers 4 ∧ ∃ z, TrueDepth hash signature key ptr address v z ∧ NormalExit hash z out

/-- The reached true CHECKSIG byte gives a normal interpreter return
after all stack updates and the reader deletion. -/
theorem AtResult.accept (result : AtResult hash signature key ptr address (headers 4) true v)
    (size : hash.length = 20)
    (space : Core.Heap.Fresh (retained ptr address (headers 4) signature key)
      permissions.readable permissions.writable 0 0 (payload 2) 1) :
    ∃ out, TrueOutput hash signature key ptr address (headers 4) v out := by
  obtain ⟨z, depth⟩ := result.trueDepth size space
  obtain ⟨out, back⟩ := depth.exit size
  exact ⟨out, rfl, z, depth, back⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
