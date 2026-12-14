import BtcLean.Impl.ISA.X86.StackCopyCalls

/-!
  # Publishing the filled x86-64 stack element

  Both byte copy paths leave the new end pointer to be stored.
  The null original vector has no elements to relocate or release.

  Checked claims:
  * The helper writes the final element length and all three stack
    pointers before checking the saved thread canary.
-/

namespace BtcLean.Impl.ISA.X86.StackCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap out : Memory}
  {base bias sp fs canary fresh ptr buf fn : Word} {n : Nat}
  {live : Word → Prop} {response : State → Option State}


/-- The constructor sets the byte vector's final length. -/
def filledHeader (m : Memory) (fresh ptr : Word) (n : Nat) : Memory :=
  storeLE 8 m (fresh + 8#64) (ptr + word n)

/-- The first stack item takes all 24 bytes of the new allocation. -/
def published (m : Memory) (stack fresh ptr : Word) (n : Nat) : Memory :=
  Output.install (filledHeader m fresh ptr n) stack fresh 24

/-- With the copied destination and length in registers, the linked
stores publish the item and reach the saved guard check. -/
theorem publish (mapped : Mapped base coreAMD64StackCopy m)
    (held : AtEnd r regs sp fresh ptr n) (cap : readLE m (sp + 24#64) 8 = 1)
    (access : UserSpan p.readable sp 112) (output : UserSpan p.writable (r 7) 24)
    (dest : UserSpan p.writable fresh 24) (away : DisjointRead fresh 24 sp 112)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 280, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 458 ∧ t.fsBase = fs ∧ t.regs 4 = sp + 8 ∧
      t.mem = published m (r 7) fresh ptr n) := by
  obtain ⟨⟨bp, old, dst, addr, left, headPtr⟩, stack, data, size⟩ := held
  x86_block mapped
  simp only [addr, data, size, zeroAdd]
  have middle := Spend.xSlot (off := 8#64) (n := 8) dest (by decide)
  refine ⟨middle, ?_⟩
  have e := Eval.mapStore (v := ptr + word n) mapped ex middle
  x86_block e
  rw [left, old, ite_eq_left (by decide)]
  x86_block e
  x86_block e
  rw [left, bp, ite_eq_left (by decide)]
  x86_block e
  rw [old, ite_eq_left (by decide)]
  x86_block e
  simp only [dst, zeroAdd, addZero, stack, BitVec.add_assoc, BitVec.reduceAdd]
  have front : UserSpan p.writable (r 7) 8 := by simpa using output.field 0 8 (by decide)
  have dstMid := Spend.xSlot (off := 8#64) (n := 8) output (by decide)
  have dstEnd := Spend.xSlot (off := 16#64) (n := 8) output (by decide)
  refine ⟨Spend.xSlot access (by decide), front, ?_⟩
  have slot := away.storeField 8 8 (by decide)
  rw [(slot.field 24 8 (by decide)).read_store, cap, headPtr]
  have g := Eval.mapStore (v := fresh) e ex front
  x86_block g
  simp only [dst, zeroAdd]
  refine ⟨dstMid, ?_⟩
  have h := Eval.mapStore (v := fresh + 24) g ex dstMid
  x86_block h
  simp only [dst, zeroAdd]
  refine ⟨dstEnd, ?_⟩
  have bound : 458 < coreAMD64StackCopy.size := by decide +kernel
  refine ⟨(ex.2 458 bound).1, _, .refl, rfl, rfl, ?_, ?_⟩
  · exact stack
  · simp only [published, filledHeader, Output.install, BtcLean.Impl.Btcd.RiscV.store64, headPtr]
    rfl

end BtcLean.Impl.ISA.X86.StackCopy
