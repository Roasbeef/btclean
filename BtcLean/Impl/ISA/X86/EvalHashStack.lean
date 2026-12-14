import BtcLean.Impl.ISA.X86.EvalHashTransfer
import BtcLean.Impl.ISA.X86.EvalLimit

/-!
  # Publishing the x86-64 HASH160 slot

  The handler fills the third slot, spills the previous stack end
  into the interpreter frame and advances the vector by one item.
  It releases the local hash buffer with its original capacity.

  Checked claims:
  * The sized-delete link is +3093 and its arguments come from the
    temporary vector and exact 20-byte width.
  * The next branch returns to the combined depth test at +638.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Hash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}


variable {slot ptr buf : Word}

private def finishPart := isa_region coreAMD64EvalScript 3032 66

/-- The publication, call and return branch start at the memmove link. -/
def stackCode := finishPart.val

/-- This is the linked publication fragment. -/
theorem stackCode_eq : stackCode = region coreAMD64EvalScript 3032 66 :=
  finishPart.property

/-- The destination end, old end spill and main stack end are
stored in that order before the temporary release. -/
def stackUpdate (m : Memory) (slot ptr sp stack : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (slot + 8) (ptr + 20)) (sp + 56#64) slot)
    (stack + 8) (slot + 24)

/-- The checked caller advances the received slot, then releases
the source digest via the sized-delete link. -/
theorem install (mapped : Mapped base stackCode m)
    (exec : UserSpan p.executable base stackCode.size)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (current : r 3 = slot) (src : r 13 = buf) (len : r 14 = 20) (dst : r 0 = ptr)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (head : readLE m (stack + 8) 8 = slot)
    (cap : readLE m (sp + 976#64) 8 = buf + 20)
    (access : UserSpan p.readable sp 1848) (spill : UserSpan p.writable (sp + 56#64) 8)
    (read : UserSpan p.readable stack 24) (write : UserSpan p.writable stack 24)
    (fill : UserSpan p.writable slot 24)
    (away : DisjointRead slot 24 sp 1848) (other : DisjointRead slot 24 stack 24)
    (outside : DisjointRead stack 24 sp 1848)
    (save : UserSpan p.writable (sp - 8) 8)
    (user : (base + 2963816).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 2963816 ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧ t.regs 7 = buf ∧ t.regs 6 = 20 ∧
      t.regs 48 = r 48 ∧
      t.mem = storeLE 8 (stackUpdate m slot ptr sp stack) (sp - 8) (base + 61)) := by
  x86_block mapped
  simp only [bp, current, len, dst, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, arg]
  have occupied := fill.field 8 8 (by decide)
  refine ⟨Spend.xSlot access (by decide), occupied, ?_⟩
  have a := Eval.mapStore (v := ptr + 20) mapped exec occupied
  x86_block a
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have keep := away.storeField 8 8 (by decide)
  have otherAt : DisjointRead (slot + 8#64) 8 (stack + 8) 8 :=
    (other.storeField 8 8 (by decide)).field 8 8 (by decide)
  rw [(keep.field 160 8 (by decide)).read_store, arg,
    otherAt.read_store, head]
  refine ⟨Spend.xSlot access (by decide), read.field 8 8 (by decide), spill, ?_⟩
  have b := Eval.mapStore (v := slot) a exec spill
  x86_block b
  simp only [zeroAdd]
  have main := write.field 8 8 (by decide)
  refine ⟨main, ?_⟩
  have c := Eval.mapStore (v := slot + 24) b exec main
  x86_block c
  simp only [bp, src, top, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have gap : DisjointRead (sp + 56#64) 8 (sp + 976#64) 8 :=
    DisjointRead.atOffsets _ (by decide)
  have gapEnd : DisjointRead (stack + 8#64) 8 (sp + 976#64) 8 :=
    (outside.storeField 8 8 (by decide)).field 976 8 (by decide)
  rw [gapEnd.read_store,
    gap.read_store, (keep.field 976 8 (by decide)).read_store, cap, BitVec.add_comm buf,
    BitVec.add_sub_cancel]
  exact ⟨Spend.xSlot access (by decide), save, user, _, .refl, rfl, rfl, rfl, bp, rfl, rfl, rfl,
    rfl, rfl⟩

/-- Returning from the temporary release jumps to the depth check
without any register or memory changes. -/
theorem resume (mapped : Mapped base stackCode m)
    (exec : UserSpan p.executable base stackCode.size)
    (next : (base + -2394).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 61, r, f, m, fs⟩ (fun t =>
      t.pc = base + -2394 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m) := by
  x86_block mapped
  exact ⟨next, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Hash
