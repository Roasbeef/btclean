import BtcLean.Impl.ISA.RV64.EvalNopNext
import BtcLean.Impl.ISA.RV64.EvalProgram

/-!
  # Preserving the RV64 interpreter frame across an operation charge

  The operation count occupies eight bytes below all saved registers.
  Its update has to preserve the next call's references, the script
  cursor and all three words of the empty data vector.

  Checked claims:
  * A charge preserves the caller's frame and guard.
  * All reads outside both stack frames still agree with the pending
    execution-data and status stores.
  * After an OP_NOP the state is ready for another linked reader call.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp data stop canary guard : Word} {r : Nat → Word}
  {m heap saved : Memory} {p : Permissions} {pos count : Nat} {t u : State}

/-- The new operation count leaves observations outside the two stack
frames unchanged. -/
theorem AfterRead.charge (frame : AfterRead r m heap sp) (count : Nat) :
    AfterRead r m (charged heap sp count) sp := by
  intro a n child parent
  exact ((parent.storeField 72 8 (by decide)).read_store _ _).trans (frame a n child parent)

/-- Updating the count word preserves the exit state, including the
guard pointer, the guard itself and every saved register. -/
theorem ExitFrame.charge (exit : ExitFrame p saved heap base sp guard canary r)
    (safe : DisjointRead sp 1744 base coreRV64EvalScript.size) (count : Nat) :
    ExitFrame p saved (charged heap sp count) base sp guard canary r := by
  obtain ⟨read, ptr, gap, sep, valid, value, outside, away⟩ := exit.check
  refine ⟨exit.image.afterStore 8 (word (count + 1)) (safe.storeField 72 8 (by decide)),
    exit.exec, exit.access, exit.aligned, exit.stack, exit.link,
    ⟨read, ((gap.storeField 72 8 (by decide)).read_store _ _).trans ptr, gap, sep,
      valid, ((outside.storeField 72 8 (by decide)).read_store _ _).trans value, outside, away⟩,
    exit.saved, ?_, exit.out, ?_, ?_, ?_⟩
  · intro off lo hi
    refine Eq.trans (DisjointRead.read_field _ _ _ _ _ _ _ ?_) (exit.kept off lo hi)
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 8 ≤ (2 ^ 64 - 72 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega
  all_goals
    simp (disch := decide) only [charged, DisjointRead.read_field]
  · exact exit.alt
  · exact exit.last
  · exact exit.empty

/-- With the checked loop update, the next iteration sees both counters
incremented, the cursor on the following byte and the saved inputs intact. -/
theorem waitingAfterNop (decoded : DecodedAt base sp data stop pos count 97 r t)
    (exit : ExitFrame p saved t.mem base sp guard canary r)
    (next : u.pc = base + 372) (mem : u.mem = charged t.mem (t.regs 2) count)
    (index : u.regs 23 = word (pos + 1))
    (regs : ∀ j, j ∉ [8, 11, 12, 13, 14, 15, 20, 23, 25, 26] → u.regs j = t.regs j) :
    Waiting base sp (data + 1) stop (pos + 1) (count + 1) r u := by
  obtain ⟨_, live, _, ver, _, active, last, refs, depth, _, minimal, cursor, _, empty⟩ := decoded
  rw [live.1] at mem
  refine ⟨next, ?_, (regs 22 (by decide)).trans ver, index, (regs 24 (by decide)).trans active,
    (regs 27 (by decide)).trans last, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [Live, regs]
    exact live
  · simp (disch := decide) only [mem, charged, References, DisjointRead.read_field]
    exact refs
  · rw [mem, charged, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact depth
  · rw [mem, charged, Scan.read_eight]
  · rw [mem, charged, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact minimal
  · rw [mem, charged, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact cursor
  · rw [mem]
    exact empty.after fun i hi =>
      ((DisjointRead.atOffsets sp (dst := 72) (src := 312) (width := 8) (count := 24)
        (by decide)).field i 8 hi).read_store _ _
  · rw [mem, charged, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact exit.alt
  · rw [mem, charged, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact exit.last

end BtcLean.Impl.ISA.RV64.Eval
