import BtcLean.Impl.ISA.X86.EvalRipemdCalls

/-!
  # The x86-64 OP_HASH160 stack pop

  The backward branch returns to the common stack handler. Its
  caller supplies the three-slot layout and the live stack field.

  Checked claims:
  * The call pops one item and requests a sized delete of its payload.
  * Only the stack end and saved link are overwritten.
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

variable {array fresh : Word} {n : Nat}

private def jumpPart := isa_region coreAMD64EvalScript 9658 5

/-- The hash finalizer returns to a backward branch. -/
def rejoinCode := jumpPart.val

/-- The backward branch is taken from the linked image. -/
theorem rejoinCode_eq : rejoinCode = region coreAMD64EvalScript 9658 5 := jumpPart.property

private def popPart := isa_region coreAMD64EvalScript 2843 56

/-- The main handler releases the vector currently on top. -/
def popCode := popPart.val

/-- This part ends at the saved link for the sized delete. -/
theorem popCode_eq : popCode = region coreAMD64EvalScript 2843 56 := popPart.property

/-- The jump after Finalize preserves the instruction inputs for the pop. -/
theorem rejoin (mapped : Mapped base rejoinCode m)
    (exec : UserSpan p.executable base rejoinCode.size)
    (user : (base + -6815).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + -6815 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m) := by
  x86_block mapped
  exact ⟨user, _, .refl, rfl, rfl, rfl, rfl⟩

/-- The live vector has three items. Decrementing the end pointer
hides only the key copy and passes its exact allocation to sized delete. -/
theorem pop (mapped : Mapped base popCode m)
    (exec : UserSpan p.executable base popCode.size)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (head : Output.Header m stack array (array + 72#64) (array + 96#64))
    (item : Output.Header m (array + 48#64) fresh (fresh + word n) (fresh + word n))
    (nonnull : fresh ≠ 0)
    (frame : UserSpan p.readable sp 1848) (read : UserSpan p.readable stack 24)
    (write : UserSpan p.writable stack 24) (slots : UserSpan p.readable array 96)
    (apart : DisjointRead stack 24 array 96)
    (save : UserSpan p.writable (sp - 8) 8)
    (user : (base + 2964005).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 2964005 ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧ t.regs 14 = stack ∧
      t.regs 7 = fresh ∧ t.regs 6 = word n ∧ t.regs 48 = r 48 ∧
      t.mem = storeLE 8 (storeLE 8 m (stack + 8) (array + 48#64)) (sp - 8) (base + 56)) := by
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg, addZero]
  have first : UserSpan p.readable stack 8 := by simpa using read.field 0 8 (by decide)
  refine ⟨Spend.xSlot frame (by decide), read.field 8 8 (by decide), first, ?_⟩
  rw [head.1, head.2.1, ite_eq_right (by simp)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg]
  refine ⟨Spend.xSlot frame (by decide), slots.field 48 8 (by decide),
    write.field 8 8 (by decide), ?_⟩
  rw [item.1]
  have kept := Eval.mapStore (v := array + 48#64) mapped exec (write.field 8 8 (by decide))
  x86_block kept
  rw [ite_eq_right (by simpa using nonnull)]
  x86_block kept
  have gap := (apart.storeField 8 8 (by decide)).field 64 8 (by decide)
  have cap := item.2.2
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at cap ⊢
  erw [gap.read_store, cap]
  rw [BitVec.add_comm fresh (word n), BitVec.add_sub_cancel]
  exact ⟨slots.field 64 8 (by decide), save, user, _, .refl, rfl, rfl, rfl, bp,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Hash
