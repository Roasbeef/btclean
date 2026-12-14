import BtcLean.Impl.ISA.X86.VerifyCopyPayload
import BtcLean.Impl.ISA.Core.Filled

/-!
  # A one-byte payload in the x86-64 P2SH stack copy

  The verifier moves the newly allocated pointer to XMM0 and
  duplicates its low word. A 16-byte store initializes the begin and
  finish fields. The length-one branch copies a single source byte.

  Checked claims:
  * The linked stores first install an empty vector with capacity one.
  * The verifier fills the new vector with the source byte, advances
    both cursors and branches to the saved stack installation code.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {base sp fs buf dst ptr : Word}

/-- Write the capacity pointer and the two identical words in XMM0. -/
def prepareCopy (m : Memory) (dst ptr : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (dst + 16#64) (ptr + 1)) dst ptr) (dst + 8#64) ptr

/-- The first three writes affect only the newly allocated vector. -/
theorem prepareCopy_frame (m : Memory) (dst ptr : Word) :
    Framed m (prepareCopy m dst ptr) dst 24 := by
  unfold prepareCopy
  rw [show storeLE 8 (storeLE 8 m (dst + 16#64) (ptr + 1)) dst ptr =
    storeLE 8 (storeLE 8 m (dst + 16#64) (ptr + 1)) (dst + 0#64) ptr by rw [BitVec.add_zero]]
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

private theorem prepared (m : Memory) (dst ptr : Word) :
    Output.Header (prepareCopy m dst ptr) dst ptr ptr (ptr + 1) := by
  unfold prepareCopy Output.Header
  rw [show storeLE 8 (storeLE 8 m (dst + 16#64) (ptr + 1)) dst ptr =
    storeLE 8 (storeLE 8 m (dst + 16#64) (ptr + 1)) (dst + 0#64) ptr by rw [BitVec.add_zero]]
  refine ⟨?_, Scan.read_eight .., ?_⟩
  · conv_lhs => arg 2; rw [← BitVec.add_zero dst]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  · simp (disch := decide) only [DisjointRead.read_field]
    exact Scan.read_eight ..

/-- After the second allocator returns, the linked verifier copies one
source byte and reaches the exit of its one-element loop. The verifier
keeps the saved vector pointer in R14. -/
theorem copySingle (mapped : Mapped base verdictCode m)
    (access : UserSpan p.readable sp 2632) (top : r 4 = sp + 1872) (bp : r 5 = sp + 2624)
    (len : r 12 = 1) (dest : r 13 = dst) (vec : r 14 = dst) (new : r 0 = ptr)
    (read : UserSpan p.readable (r 3) 24) (write : UserSpan p.writable dst 24)
    (input : UserSpan p.readable buf 1) (space : UserSpan p.writable ptr 1)
    (apart : DisjointRead ptr 1 buf 1)
    (source : DisjointRead dst 24 (r 3) 24) (target : DisjointRead ptr 1 dst 24)
    (stack : DisjointRead dst 24 sp 2632) (heap : DisjointRead ptr 1 sp 2632)
    (first : readLE m (r 3) 8 = buf) (last : readLE m (r 3 + 8) 8 = buf + 1)
    (endPtr : readLE m (sp + 1904#64) 8 = r 3 + 24)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1342, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1637 ∧ t.fsBase = fs ∧ Live sp (r 15) t.regs ∧ t.regs 14 = dst ∧
      Output.Filled (prepareCopy m dst ptr) t.mem dst ptr (ptr + 1) buf 1) := by
  have tail := Spend.xSlot (off := 16#64) (n := 8) write (by decide)
  have pair : UserSpan p.writable dst 16 := by simpa using write.field 0 16 (by decide)
  have head : UserSpan p.writable dst 8 := by simpa using write.field 0 8 (by decide)
  have mid := Spend.xSlot (off := 8#64) (n := 8) write (by decide)
  have src : UserSpan p.readable (r 3) 8 := by simpa using read.field 0 8 (by decide)
  have distance : buf + 1 - buf = (1 : Word) := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  x86_block mapped
  simp only [zeroAdd, len, new, dest, BitVec.add_comm (1 : Word)]
  refine ⟨tail, ?_⟩
  have a := Eval.mapStore (v := ptr + 1) mapped ex tail
  x86_block a
  simp only [zeroAdd, addZero, dest]
  refine ⟨pair, ?_⟩
  have code : Mapped base verdictCode (prepareCopy m dst ptr) :=
    Eval.mapStore (Eval.mapStore a ex head) ex mid
  x86_block code
  simp only [zeroAdd, addZero]
  refine ⟨src, Spend.xSlot read (by decide), ?_⟩
  have start : DisjointRead dst 24 (r 3) 8 := by simpa using source.field 0 8 (by decide)
  have finish : DisjointRead dst 24 (r 3 + 8) 8 := source.field 8 8 (by decide)
  have keep := prepareCopy_frame m dst ptr
  rw [keep _ _ start, keep _ _ finish, first, last, distance, ite_eq_left (by decide)]
  x86_block code
  x86_block code
  simp only [zeroAdd, addZero]
  refine ⟨input, space, ?_⟩
  let init := prepareCopy m dst ptr
  let copied := storeLE 1 init ptr (readLE init buf 1)
  have next : Mapped base verdictCode copied := Eval.mapStore code ex space
  x86_block next
  x86_block next
  simp only [zeroAdd, dest, BitVec.reduceAdd, BitVec.reduceNeg]
  refine ⟨mid, ?_⟩
  have done : Output.Filled init (store64 copied (dst + 8) (ptr + 1))
      dst ptr (ptr + 1) buf 1 := by
    apply (prepared m dst ptr).filled target
    simpa only [Tokenizer.word, BitVec.add_zero] using
      (Copy.start (m := init)).advance apart (by decide) (by decide)
  have finalCode := Eval.mapStore (v := ptr + 1) next ex mid
  x86_block finalCode
  x86_frame bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  have off := stack.field 1904 8 (by decide)
  have ok := done.read off (heap.field 1904 8 (by decide))
  erw [ok.trans ((keep _ _ off).trans endPtr), ite_eq_left (by simp)]
  exact ⟨(ex.2 1637 (by decide +kernel)).1, _, .refl, rfl, rfl, ⟨top, bp, rfl⟩, vec, done⟩

end BtcLean.Impl.ISA.X86.Verify
