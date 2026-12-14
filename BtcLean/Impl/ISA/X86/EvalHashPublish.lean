import BtcLean.Impl.ISA.X86.EvalHashFill
import BtcLean.Impl.ISA.X86.VerifyTruth

/-!
  # The x86-64 HASH160 branch

  The handler restores the stack pointer in the interpreter frame
  and writes the result vector end. The saved opcode selects
  OP_HASH160 among four other hash operations.

  Checked claims:
  * The selected branch prepares to clear thirteen words at
    the SHA context before invoking the constructor.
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

private def hotPiece := isa_region coreAMD64EvalScript 2768 64
private def shaPiece := isa_region coreAMD64EvalScript 9523 14

/-- Finishing the result vector precedes the hash tests. -/
def tests := hotPiece.val

/-- This is the start of the shared SHA-256 work on the OP_HASH160 path. -/
def beginSha := shaPiece.val

/-- Both blocks are cuts of the linked EvalScript body. -/
theorem publish_eq : tests = region coreAMD64EvalScript 2768 64 ∧
    beginSha = region coreAMD64EvalScript 9523 14 :=
  ⟨hotPiece.property, shaPiece.property⟩

/-- Publishing the vector writes its final size. -/
def published (m : Memory) (sp buf : Word) :=
  storeLE 8 (filled m sp buf) (sp + 968#64) (buf + 20)

variable {buf : Word}

set_option maxHeartbeats 950000 in
-- The four opcode tests all branch inside the image.
/-- OP_HASH160 takes the fourth branch, preparing a zero fill
of the 104-byte SHA object at frame offset 1488. -/
theorem publish (mapped : Mapped base tests m)
    (arm : Mapped (base + 6755) beginSha m)
    (bp : r 5 = sp + 1840) (endPtr : r 3 = buf + 20)
    (restored : r 10 = readLE m (sp + 160#64) 8)
    (op : readLE m (sp + 180#64) 4 = 169)
    (access : UserSpan p.readable sp 1848) (dest : UserSpan p.writable sp 1848)
    (ex : UserSpan p.executable base tests.size)
    (coldEx : UserSpan p.executable (base + 6755) beginSha.size)
    (valid : (base + 6769).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 6769 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 13 = r 13 ∧ t.regs 12 = r 12 ∧ t.regs 48 = r 48 ∧
      t.regs 7 = sp + 1488 ∧ t.regs 1 = 13 ∧ t.regs 0 = 0 ∧
      t.mem = storeLE 8 m (sp + 968#64) (buf + 20)) := by
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, op, restored,
    Verify.restoreWord]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot dest (by decide), ?_⟩
  x86_block mapped
  simp only [bp, endPtr, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have finish := Spend.xSlot (off := 968#64) (n := 8) dest (by decide)
  refine ⟨finish, ?_⟩
  have text := Eval.mapStore (v := buf + 20) mapped ex finish
  have next := Eval.mapStore (v := buf + 20) arm coldEx finish
  x86_block text
  x86_block text
  x86_block text
  x86_block text
  change CheckedArrives p ⟨base + 6755, _, _, _, _⟩ _
  generalize entry : base + 6755 = start at next coldEx ⊢
  rw [← BitVec.add_zero start]
  x86_block next 14
  rw [← entry, BitVec.add_assoc]
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  exact ⟨valid, _, .refl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Hash
