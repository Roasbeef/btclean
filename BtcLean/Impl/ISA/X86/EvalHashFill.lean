import BtcLean.Impl.ISA.X86.EvalHashFrame

/-!
  # Initializing the x86-64 digest vector

  The handler writes one byte and three overlapping words.
  At an eight-byte aligned allocation, the interior loop has
  exactly one iteration.

  Checked claims:
  * The linked fill uses only the 20-byte allocation and the
    temporary header and reaches EvalScript+2768.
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

private def headerPiece := isa_region coreAMD64EvalScript 2675 93

/-- The vector fill ends at the publication code. -/
def fillCode := headerPiece.val

/-- The fill is a subrange of the linked interpreter. -/
theorem fillCode_eq : fillCode = region coreAMD64EvalScript 2675 93 :=
  headerPiece.property

/-- The inlined fill writes the first byte, both vector bounds
and two unaligned words on either side of the middle. -/
def initial (m : Memory) (sp buf : Word) : Memory :=
  let a := storeLE 1 m buf 0
  let b := storeLE 8 a (sp + 960#64) buf
  let c := storeLE 8 b (sp + 976#64) (buf + 20)
  storeLE 8 (storeLE 8 c (buf + 1#64) 0) (buf + 12#64) 0

/-- The aligned interior needs only one more zero word. -/
def filled (m : Memory) (sp buf : Word) : Memory :=
  storeLE 8 (initial m sp buf) (buf + 8#64) 0

variable {buf : Word}

set_option maxHeartbeats 1800000 in
-- Check each overlapping store and the interior loop as separate blocks.
/-- Exactly twenty writable bytes suffice for the four
overlapping stores. The frame and top-slot pointer survive. -/
theorem fill (mapped : Mapped base fillCode m)
    (bp : r 5 = sp + 1840) (ptr : r 0 = buf) (len : r 3 = 20) (size : r 14 = 20)
    (round : (buf + 9) &&& -8 = buf + 8)
    (access : UserSpan p.readable sp 1848) (dest : UserSpan p.writable sp 1848)
    (valid : (base + 93).toNat < 2 ^ 47)
    (space : UserSpan p.writable buf 20) (ex : UserSpan p.executable base fillCode.size) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 93 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 13 = r 13 ∧ t.regs 12 = r 12 ∧ t.regs 48 = r 48 ∧
      t.regs 3 = buf + 20 ∧
      t.regs 10 = readLE (initial m sp buf) (sp + 160#64) 8 ∧
      t.mem = filled m sp buf) := by
  x86_block mapped
  simp only [bp, ptr, len, size, zeroAdd, BitVec.reduceAdd]
  have first : UserSpan p.writable buf 1 := by simpa using space.field 0 1 (by decide)
  rw [addZero, BitVec.add_comm 20 buf]
  refine ⟨first, ?_⟩
  have a := Eval.mapStore (v := 0) mapped ex first
  x86_block a
  simp only [bp, ptr, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have start := Spend.xSlot (off := 960#64) (n := 8) dest (by decide)
  refine ⟨start, ?_⟩
  have b := Eval.mapStore (v := buf) a ex start
  x86_block b
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have stop := Spend.xSlot (off := 976#64) (n := 8) dest (by decide)
  refine ⟨stop, ?_⟩
  have c := Eval.mapStore (v := buf + 20) b ex stop
  x86_block c
  simp only [ptr, round, zeroAdd, BitVec.reduceAdd]
  have left := space.field 1 8 (by decide)
  refine ⟨left, ?_⟩
  have d := Eval.mapStore (v := 0) c ex left
  x86_block d
  simp only [ptr, zeroAdd, BitVec.reduceAdd]
  have right := space.field 12 8 (by decide)
  refine ⟨right, ?_⟩
  have e := Eval.mapStore (v := 0) d ex right
  x86_block e
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  have mid := space.field 8 8 (by decide)
  refine ⟨mid, ?_⟩
  have g := Eval.mapStore (v := 0) e ex mid
  x86_block g
  have delta : buf + 1 - (buf + 8) = -7 := by
    rw [← BitVec.sub_sub, BitVec.add_comm buf 1, BitVec.add_sub_cancel]
    rfl
  rw [delta, ite_eq_right (by decide)]
  exact ⟨valid, _, .refl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Hash
