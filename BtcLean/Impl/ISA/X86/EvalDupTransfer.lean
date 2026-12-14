import BtcLean.Impl.ISA.X86.EvalDupPrepare

/-!
  # Two copy paths in x86-64 OP_DUP

  The single-byte path loads the end and capacity of the main
  stack before the copy. Longer inputs load them after memmove.

  Checked claims:
  * The one-byte path writes exactly the inherited byte.
  * The linked call passes the source, destination and length to
    the import stub and reloads both stack bounds on return.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs ptr old stack buf script : Word} {n : Nat}

private def testPiece := isa_region coreAMD64EvalScript 9663 21
private def bytePiece := isa_region coreAMD64EvalScript 10391 16

/-- The cold branch distinguishes one byte from an empty vector. -/
def testCode := testPiece.val

/-- The cold branch reads the source byte and writes it to the temporary. -/
def byteCode := bytePiece.val

/-- Both cold blocks are cut from the pinned interpreter. -/
theorem cold_eq : testCode = region coreAMD64EvalScript 9663 21 ∧
    byteCode = region coreAMD64EvalScript 10391 16 := ⟨testPiece.property, bytePiece.property⟩

/-- The publication point retains the interpreter frame, the temporary
allocation and its length, and the full main stack end and capacity. -/
def Ready (base sp fs script ptr old : Word) (n : Nat) (t : State) : Prop :=
  t.pc = base + 175 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧
    t.regs 12 = script ∧ t.regs 1 = ptr ∧ t.regs 14 = word n ∧
    t.regs 3 = old + 24 ∧ t.regs 7 = old + 24

/-- With length one the cold blocks retain the full stack bounds,
copy the byte and rejoin the common end update. -/
theorem inlineCopy {front : Word} (test : Mapped (base + 3007) testCode m)
    (code : Mapped (base + 3735) byteCode m)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (reg : r 1 = ptr) (src : r 6 = buf)
    (access : UserSpan p.readable sp 1848) (arg : readLE m (sp + 160#64) 8 = stack)
    (read : UserSpan p.readable stack 24)
    (head : Output.Header m stack front (old + 24) (old + 24))
    (source : UserSpan p.readable buf 1) (dest : UserSpan p.writable ptr 1)
    (apart : DisjointRead ptr 1 buf 1) (next : (base + 175).toNat < 2 ^ 47)
    (cold : UserSpan p.executable (base + 3007) testCode.size)
    (ex : UserSpan p.executable (base + 3735) byteCode.size) :
    CheckedArrives p ⟨base + 3007, r, .compare true (word 1) 1, m, fs⟩ (fun t =>
      Ready base sp fs (r 12) ptr old 1 t ∧ Core.Copy.Prefix m t.mem buf ptr 1 1) := by
  generalize line : base + 3007 = whereAt at test cold ⊢
  rw [← BitVec.add_zero whereAt]
  x86_block test
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), ?_⟩
  rw [head.2.1, head.2.2, ← line, BitVec.add_assoc]
  change CheckedArrives p ⟨base + 3735, _, _, _, _⟩ _
  generalize entry : base + 3735 = bytesAt at code ex ⊢
  rw [← BitVec.add_zero bytesAt]
  x86_block code
  simp only [src, reg, zeroAdd, addZero]
  refine ⟨source, dest, ?_⟩
  have a := Eval.mapStore (v := readLE m buf 1) code ex dest
  x86_block a
  rw [← entry, BitVec.add_assoc]
  refine ⟨next, _, .refl, ⟨rfl, rfl, top, bp, rfl, reg, rfl, rfl, rfl⟩, ?_⟩
  have copy := (Core.Copy.start (m := m)).advance apart (by decide) (by decide)
  simpa only [word, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using copy

/-- The checked memmove call sets all three arguments and keeps the
length in the callee-saved R14. -/
theorem call (mapped : Mapped base handler m)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (reg : r 1 = ptr) (src : r 6 = buf)
    (len : r 0 = word n) (write : UserSpan p.writable (sp - 8) 8)
    (target : (base + -8195520).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 143, r, f, m, fs⟩ (fun t =>
      t.pc = base + -8195520 ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 7 = ptr ∧ t.regs 6 = buf ∧ t.regs 2 = word n ∧ t.regs 5 = sp + 1840 ∧
      t.regs 12 = r 12 ∧ t.regs 14 = word n ∧
      t.mem = storeLE 8 m (sp - 8) (base + 157)) := by
  x86_block mapped
  simp only [top]
  exact ⟨write, target, _, .refl, rfl, rfl, rfl, reg, src, len, bp, rfl, len, rfl⟩

/-- The return site loads the full stack bounds and rejoins
the one-byte path with the temporary in RCX. -/
theorem reload {front : Word} (mapped : Mapped base handler m)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (reg : r 0 = ptr) (len : r 14 = word n)
    (access : UserSpan p.readable sp 1848) (arg : readLE m (sp + 160#64) 8 = stack)
    (read : UserSpan p.readable stack 24)
    (head : Output.Header m stack front (old + 24) (old + 24))
    (ex : UserSpan p.executable base handler.size) :
    CheckedArrives p ⟨base + 157, r, f, m, fs⟩ (fun t =>
      Ready base sp fs (r 12) ptr old n t ∧ t.mem = m) := by
  x86_block mapped 175
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), ?_⟩
  rw [head.2.1, head.2.2]
  exact ⟨(ex.2 175 (by decide +kernel)).1, _, .refl,
    ⟨rfl, rfl, top, bp, rfl, reg, len, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Dup
