import BtcLean.Impl.ISA.X86.EvalHashDispatch

/-!
  # The x86-64 OP_HASH160 result vector request

  The hash opcodes share the same table destination. The opcode
  register selects the cold branch for a 20-byte digest. The key
  stays in the last occupied slot while the result vector is empty.

  Checked claims:
  * With three occupied slots, the linked OP_HASH160 handler
    requests 20 bytes and retains the address of the third slot.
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

private def bodyPiece := isa_region coreAMD64EvalScript 2564 111
private def coldPiece := isa_region coreAMD64EvalScript 8134 16

/-- The hash handler through the linked operator new call. -/
def handler := bodyPiece.val

/-- The cold arm selects the shorter digest. -/
def cold := coldPiece.val

/-- The two blocks come from the original mapped interpreter. -/
theorem code_eq : handler = region coreAMD64EvalScript 2564 111 ∧
    cold = region coreAMD64EvalScript 8134 16 := ⟨bodyPiece.property, coldPiece.property⟩

/-- The interpreter clears the capacity word, then both vector bounds. -/
def cleared (m : Memory) (sp : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 976#64) 0) (sp + 960#64) 0) (sp + 968#64) 0

private theorem alignedTemp (aligned : sp.toNat % 16 = 0) : (sp + 960#64).toNat % 16 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 1700000 in
-- Check both hot and cold blocks through the pushed allocation link.
/-- With two inherited items and the copied key, OP_HASH160
retains the key slot in R13 and requests a 20-byte vector. -/
theorem request (mapped : Mapped base handler m)
    (arm : Mapped (base + 5570) cold m)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (opcode : r 6 = 169)
    (aligned : sp.toNat % 16 = 0)
    (access : UserSpan p.readable sp 1848) (dest : UserSpan p.writable sp 1848)
    (write : UserSpan p.writable (sp - 8) 8)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (read : UserSpan p.readable stack 24)
    (head : Output.Header m stack old (old + 72) (old + 96))
    (target : (base + 2971324).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base handler.size)
    (small : UserSpan p.executable (base + 5570) cold.size) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 2971324 ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 3 = 20 ∧ t.regs 7 = 20 ∧
      t.regs 13 = old + 48 ∧ t.regs 14 = 20 ∧ t.regs 12 = r 12 ∧
      t.mem = storeLE 8 (cleared m sp) (sp - 8) (base + 111)) := by
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg, addZero]
  have obj : UserSpan p.readable stack 8 := by simpa using read.field 0 8 (by decide)
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot read (by decide), obj, ?_⟩
  have width : old + 72 - old = 72 := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [head.2.1, head.1, width, ite_eq_right (by simp)]
  x86_block mapped
  x86_block mapped
  simp only [opcode, zeroAdd, BitVec.reduceNeg, BitVec.reduceAdd]
  rw [ite_eq_right (by decide)]
  x86_block mapped
  rw [opcode, ite_eq_left (by decide)]
  change CheckedArrives p ⟨base + 5570, _, _, _, _⟩ _
  generalize entry : base + 5570 = start at arm small ⊢
  rw [← BitVec.add_zero start]
  x86_block arm
  rw [← entry, BitVec.add_assoc]
  change CheckedArrives p ⟨base + 81, _, _, _, _⟩ _
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot dest (by decide), ?_⟩
  have a := Eval.mapStore (v := 0) mapped ex
    (Spend.xSlot (off := 976#64) (n := 8) dest (by decide))
  x86_block a
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot dest (by decide), alignedTemp aligned, ?_⟩
  have b := Eval.mapStore (v := 0) a ex (Spend.xSlot (off := 960#64) (n := 8) dest (by decide))
  have c := Eval.mapStore (v := 0) b ex (Spend.xSlot (off := 968#64) (n := 8) dest (by decide))
  x86_block c
  simp only [top]
  exact ⟨write, target, _, .refl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Hash
