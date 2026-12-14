import BtcLean.Impl.ISA.X86.EvalPayloadSpareSetup

/-!
  # Publishing an in-place push in x86-64 EvalScript

  The payload end becomes visible first. The caller spills the previous
  stack end at frame offset 112, advances the stack, then overwrites only
  the low four bytes of that spill with the active marker.

  Checked claims:
  * The checked stores advance both vector ends as prescribed.
  * The linked shift and multiply compute the exact next main stack depth.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd addZero)
open Numeric (handler)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs ptr array elt stack limit a : Word} {d count n : Nat} {t : State}

/-- The in-place append writes the payload end, the old stack iterator,
the new stack end and the four-byte active marker, in that order. -/
def sparePublished (m : Memory) (sp stack elt ptr : Word) (n : Nat) : Memory :=
  storeLE 4 (storeLE 8 (storeLE 8 (storeLE 8 m (elt + 8#64) (ptr + word n))
    (sp + 112#64) elt) (stack + 8) (elt + 24)) (sp + 112#64) (-1)

/-- Advancing the old end by an element gives the next iterator. -/
theorem spareNext (array : Word) (d : Nat) :
    array + word (24 * d) + 24 = array + word (24 * (d + 1)) := by
  rw [Nat.mul_add, Nat.mul_one, word, word, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

/-- After copying the payload, EvalScript advances the stack and reaches
the depth test with both alternate iterators null and R12 retained. -/
theorem sparePublish {script : Word}
    (mapped : Mapped base handler m)
    (top : r 4 = sp) (held : SpareSaved r sp elt script n) (reg : r 1 = ptr)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (alt : readLE m (sp + 320#64) 8 = 0)
    (last : readLE m (sp + 328#64) 8 = 0)
    (read : UserSpan p.readable stack 24) (sw : UserSpan p.writable stack 24)
    (dest : UserSpan p.writable elt 24)
    (head : Output.Header m stack array elt limit) (off : elt = array + word (24 * d))
    (gap : DisjointRead elt 24 sp 1848) (free : DisjointRead elt 24 stack 24)
    (sep : DisjointRead sp 1848 stack 24)
    (fits : 24 * (d + 1) < 2 ^ 63) (target : (base + -410).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 793, r, f, m, fs⟩ (fun t =>
      t.pc = base + -410 ∧ t.fsBase = fs ∧ t.mem = sparePublished m sp stack elt ptr n ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.regs 2 = word (d + 1) ∧
      t.regs 13 = 0 ∧ t.regs 15 = 0 ∧ t.regs 12 = script) := by
  obtain ⟨bp, dst, obj, len⟩ := held
  x86_block mapped
  simp only [bp, dst, reg, len, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    arg, alt]
  have endWrite := Spend.xSlot (off := 8#64) (n := 8) dest (by decide)
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), endWrite, ?_⟩
  have a := Eval.mapStore (v := ptr + word n) mapped ex endWrite
  x86_block a
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have spill := Spend.xSlot (off := 112#64) (n := 8) write (by decide)
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot read (by decide), spill, ?_⟩
  have separate : DisjointRead (elt + 8#64) 8 (stack + 8) 8 :=
    (free.storeField 8 8 (by decide)).field 8 8 (by decide)
  rw [((gap.storeField 8 8 (by decide)).field 328 8 (by decide)).read_store,
    separate.read_store, last, head.2.1]
  have b := Eval.mapStore (v := elt) a ex spill
  x86_block b
  simp only [zeroAdd]
  have pub := Spend.xSlot (off := 8#64) (n := 8) sw (by decide)
  refine ⟨pub, ?_⟩
  have c := Eval.mapStore (v := elt + 24) b ex pub
  x86_block c
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have mark := Spend.xSlot (off := 112#64) (n := 4) write (by decide)
  refine ⟨mark, ?_⟩
  have e := Eval.mapStore (v := -1) c ex mark
  x86_block e
  simp only [zeroAdd, addZero]
  refine ⟨by simpa using read.field 0 8 (by decide), ?_⟩
  have first : readLE (sparePublished m sp stack elt ptr n) stack 8 = array := by
    unfold sparePublished
    have pre : DisjointRead (stack + 8) 8 stack 8 := by
      simpa using DisjointRead.atOffsets stack (dst := 8) (width := 8) (src := 0)
        (count := 8) (by decide)
    have clear : DisjointRead sp 1848 stack 8 := by simpa using sep.field 0 8 (by decide)
    have hdr : DisjointRead elt 24 stack 8 := by simpa using free.field 0 8 (by decide)
    rw [(clear.storeField 112 4 (by decide)).read_store, pre.read_store,
      (clear.storeField 112 8 (by decide)).read_store, (hdr.storeField 8 8 (by decide)).read_store,
      head.1]
  refine ⟨target, _, .refl, rfl, rfl, rfl, top, bp, ?_, rfl, rfl, obj⟩
  have cur : elt + 24 = array + word (24 * (d + 1)) := by rw [off, spareNext]
  have num := RV64.Eval.count array fits
  unfold word at cur
  rw [← cur, ← first] at num
  exact num

end BtcLean.Impl.ISA.X86.Eval.Payload
