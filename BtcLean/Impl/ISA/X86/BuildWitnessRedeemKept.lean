import BtcLean.Impl.ISA.X86.BuildWitnessRedeemAccess

/-!
  # The saved words of btcd's search in a P2SH input on x86-64

  buildWitnessProgram saves its arguments in its frame and in the frame of its
  caller. It reads them again after its calls.

  Checked claim:
  * The calls write only below the saved words.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m out : Memory} {sp vm ptr cap ra bp w : Word}

/-- The words in the frame of the helper that it reads after its calls. The byte for
the witness is `w`. -/
structure Kept (m : Memory) (sp vm ptr len cap bp ra : Word) (w : Word := 0) : Prop where
  /-- The engine. -/
  recv : readLE m (frame sp + 104#64) 8 = vm
  /-- The input script. -/
  start : readLE m (frame sp + 112#64) 8 = ptr
  /-- Its length. -/
  size : readLE m (frame sp + 120#64) 8 = len
  /-- Its capacity. -/
  most : readLE m (frame sp + 128#64) 8 = cap
  /-- Whether there is a witness. -/
  empty : readLE m (frame sp + 160#64) 1 = w
  /-- The frame pointer of the caller. -/
  saved : readLE m (frame sp + 88#64) 8 = bp
  /-- The return address. -/
  dest : readLE m (frame sp + 96#64) 8 = ra

/-- The calls of the helper write below these words. -/
theorem Kept.after {len : Word} (h : Kept m sp vm ptr len cap bp ra w)
    (framed : Framed m out (lowest sp) 384) : Kept out sp vm ptr len cap bp ra w := by
  have far (off : Word) (n : Nat) (off' : Word) (eq : 296 + off = off')
      (apart : DisjointRead (lowest sp + 0#64) 384 (lowest sp + off') n) :
      readLE out (frame sp + off) n = readLE m (frame sp + off) n := by
    rw [← (lowest_at sp).2.1, BitVec.add_assoc, eq]
    rw [BitVec.add_zero] at apart
    exact framed _ _ apart
  exact ⟨(far 104 8 400 rfl (DisjointRead.atOffsets _ (by decide))).trans h.recv,
    (far 112 8 408 rfl (DisjointRead.atOffsets _ (by decide))).trans h.start,
    (far 120 8 416 rfl (DisjointRead.atOffsets _ (by decide))).trans h.size,
    (far 128 8 424 rfl (DisjointRead.atOffsets _ (by decide))).trans h.most,
    (far 160 1 456 rfl (DisjointRead.atOffsets _ (by decide))).trans h.empty,
    (far 88 8 384 rfl (DisjointRead.atOffsets _ (by decide))).trans h.saved,
    (far 96 8 392 rfl (DisjointRead.atOffsets _ (by decide))).trans h.dest⟩

end BtcLean.Impl.ISA.X86.BuildWitness
