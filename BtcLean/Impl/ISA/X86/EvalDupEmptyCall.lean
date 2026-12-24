import BtcLean.Impl.ISA.X86.EvalDupEmptyRequest
import BtcLean.Impl.ISA.X86.EvalDupGrowCall

/-!
  # Calling the x86-64 growth helper for an empty copy

  The short-length test sends zero to the publication store. The full
  stack then passes the null temporary to the growth helper.

  Checked claims:
  * The cold test skips the byte copy and publishes a null end cursor.
  * The call pushes the ordinary return link and names the temporary.
  * On return a null temporary skips the sized delete.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)
open Payload (sparePrepared sparePrepared_frame)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs old stack script : Word}

private def shortPiece := isa_region coreAMD64EvalScript 9663 43

/-- The cold test continues into the publication of a zero length. -/
def shortCode := shortPiece.val

/-- The longer cold block is cut from the pinned interpreter. -/
theorem short_eq : shortCode = region coreAMD64EvalScript 9663 43 := shortPiece.property

/-- A zero length passes both cold branches and rejoins the full
stack path before the growth helper call. -/
theorem emptyPublish {front : Word} (short : Mapped (base + 3007) shortCode m)
    (bp : r 5 = sp + 1840) (reg : r 1 = 0) (len : r 0 = 0)
    (access : UserSpan p.readable sp 1848) (dest : UserSpan p.writable sp 1848)
    (arg : readLE m (sp + 160#64) 8 = stack) (read : UserSpan p.readable stack 24)
    (head : Output.Header m stack front (old + 24) (old + 24))
    (next : (base + 194).toNat < 2 ^ 47)
    (cold : UserSpan p.executable (base + 3007) shortCode.size) :
    CheckedArrives p ⟨base + 3007, r, .compare true 0 1, m, fs⟩ (fun t =>
      t.pc = base + 194 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = sp + 1840 ∧
      t.regs 12 = r 12 ∧ t.regs 7 = old + 24 ∧ t.mem = storeLE 8 m (sp + 744#64) 0) := by
  generalize line : base + 3007 = whereAt at short cold ⊢
  rw [← BitVec.add_zero whereAt]
  x86_block short
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), ?_⟩
  rw [head.2.1, head.2.2]
  x86_block short
  simp only [bp, reg, len, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have endWrite := Spend.xSlot (off := 744#64) (n := 8) dest (by decide)
  refine ⟨endWrite, ?_⟩
  have a := Eval.mapStore (v := 0) short cold endWrite
  x86_block a
  rw [ite_eq_left (by simp), ← line]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceOfInt]
  exact ⟨next, _, .refl, rfl, rfl, rfl, bp, rfl, rfl, rfl⟩

/-- The call block passes the old end, the main stack and the
temporary header, then pushes the return link. -/
theorem emptyGrow (mapped : Mapped base handler m)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (last : r 7 = old + 24)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable (sp - 8) 8)
    (arg : readLE m (sp + 160#64) 8 = stack) (target : (base + -429472).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 194, r, f, m, fs⟩ (fun t =>
      t.pc = base + -429472 ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧
      t.regs 7 = stack ∧ t.regs 6 = old + 24 ∧ t.regs 2 = sp + 736 ∧
      t.mem = storeLE 8 m (sp - 8) (base + 219)) := by
  x86_block mapped
  simp only [top, bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg]
  exact ⟨Spend.xSlot access (by decide), write, target, _, .refl,
    rfl, rfl, rfl, bp, rfl, rfl, last, rfl, rfl⟩

/-- A null temporary jumps to the combined depth check without
a delete. -/
theorem emptyRelease (mapped : Mapped base handler m) (bp : r 5 = sp + 1840)
    (access : UserSpan p.readable sp 1848) (null : readLE m (sp + 736#64) 8 = 0)
    (next : (base + -6018).toNat < 2 ^ 47) (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 219, r, f, m, fs⟩ (fun t =>
      t.pc = base + -6018 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ t.mem = m) := by
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [null, ite_eq_left (by decide)]
  exact ⟨next, _, .refl, rfl, rfl, rfl, bp, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Dup
