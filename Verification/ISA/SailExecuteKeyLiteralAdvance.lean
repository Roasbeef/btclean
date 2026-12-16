import SailExecuteKeyLiteralContext

/-!
  # Returning to the RV64 interpreter after each locking opcode

  Use the same paired Step return and loop back edge at each
  position. Carry the only write to the engine into the following
  token read.

  Checked claims:
  * The real Step return and the loop reach the next opcode with the
    same frames and one advance of the instruction ordinal.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open EngineWitness (old live permissions)
open PushFixture (ram ordinary)
open Spend (keyHashLength)
open Execute (PushReady PushAfter)

set_option maxRecDepth 65536

variable {m : Memory} {i : Nat} {sig h : List UInt8} {t : State}

/-- Step returns success to the interpreter, which reaches the next
Step entry on the same states in both execution models. -/
def Advanced (t u : State) : Prop :=
  ∃ mid, Returns permissions t (· = mid) ∧
    mid.pc = btcdRV64ExecuteLoopBase + 40 ∧ mid.regs 10 = 0 ∧
    mid.regs 11 = 0 ∧ mid.regs 12 = 0 ∧ CheckedTrace permissions mid u ∧
    PairedReturnIn ram DupImages t (· = mid) ∧
    Relation.ReflTransGen (PairedIn ram DupImages) mid u

/-- A bounded stack with a further locking opcode returns through
the paired Step and loop, incrementing just the opcode ordinal. -/
theorem Locking.advance {pos depth ordinal charge : Nat} (lock : Locking m i sig h)
    (after : PushAfter live m old (EngineWitness.window 0) (EngineWitness.window 2)
      0x5000 0x6000 0x9000 1 (Script.payToPubKeyHashScript h) pos 25 depth ordinal charge t)
    (size : h.length = 20) (inside : pos < 25) (bound : depth ≤ 1000) :
    ∃ u, Advanced t u ∧
      u.mem = storeLE 8 t.mem (EngineWitness.window 0 + 160) (word (ordinal + 1)) ∧
      PushReady live m old (EngineWitness.window 0) (EngineWitness.window 2)
        0x5000 0x6000 0x9000 1 (Script.payToPubKeyHashScript h)
        pos 25 depth (ordinal + 1) charge u := by
  obtain ⟨_, _, _, _, _, success⟩ := lock.built
  have clear := EngineWitness.clear (i := 0) (n := 440) (by decide) (by decide)
  have small := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  obtain ⟨before, mid, path, jump, last, pc, _, _, no, nil, val, stored,
      u, run, same, ready⟩ :=
    after.nextStep lock.context lock.env lock.images lock.parser
      (Execute.returnedFrame success).engine clear small (inside.trans_eq (keyHashLength size).symm)
      bound
  have loaded := lock.loaded after.kept
  have ret : Returns policy t (· = mid) := ⟨before, mid, path, jump, last, rfl⟩
  have back := paired_end ordinary dup_gap loaded ret
  have entry := paired_segment ordinary dup_gap (loaded.after (path.tail last)) run
    (by rw [ready.pc]; decide)
  exact ⟨u, ⟨mid, ⟨before, mid, path.mono allowed, jump, liftStep allowed last, rfl⟩,
    pc, no, nil, val, run.mono allowed, back, entry⟩, same.trans stored, ready⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Locking.advance

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
