import BtcLean.Impl.ISA.RV64.EvalLimit
import BtcLean.Impl.ISA.RV64.EvalSeparator
import BtcLean.Script.CodeSeparator

/-!
  # The RV64 OP_CODESEPARATOR handler

  The reader has already advanced the cursor. The handler records
  that pointer as the next script suffix and writes the current
  zero-based opcode position into ScriptExecutionData. Only the
  suffix boundary matters for the base Script specification.

  Checked claims:
  * The two writes are the only memory effects before the stack check.
  * The suffix pointer agrees with CodeSeparator.executed in base
    Script. The four-byte execution field holds the opcode ordinal.
  * The handler computes the main stack depth and restores both
    alternate-stack bounds before rejoining the limit comparison.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

private def storeWindow := isa_region coreRV64EvalScript 5192 38

/-- The direct separator handler through the jump to the stack test. -/
def separatorCode := storeWindow.val

/-- The direct handler occupies offsets 5192 through 5229 of the pinned interpreter. -/
theorem separatorCode_eq : separatorCode = region coreRV64EvalScript 5192 38 :=
  storeWindow.property

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base a data : Word} {n : Nat}

/-- The saved suffix pointer and the execution data field after OP_CODESEPARATOR. -/
def separated (m : Memory) (sp data pos : Word) : Memory :=
  storeLE 4 (store64 m (sp + 48) (readLE m (sp + 208) 8)) (data + 36) pos

/-- The saved script suffix starts just after OP_CODESEPARATOR,
and the execution field receives the zero-based opcode position.
All reads outside those two fields retain their original values. -/
theorem separated_fields {sp start : Word} {nextByte pos : Nat}
    (cursor : readLE m (sp + 208) 8 = start + word nextByte)
    (apart : DisjointRead (data + 36) 4 (sp + 48) 8) :
    let out := separated m sp data (word pos)
    let sep := Script.CodeSeparator.executed nextByte (UInt32.ofNat pos) false
    readLE out (sp + 48) 8 = start + word sep.byteAfter ∧
    (readLE out (data + 36) 4).truncate 32 = (UInt32.ofNat pos).toBitVec ∧
    ∀ a k, DisjointRead (sp + 48) 8 a k → DisjointRead (data + 36) 4 a k →
      readLE out a k = readLE m a k := by
  dsimp only [separated]
  rw [apart.read_store, readLE_store64, cursor, Script.CodeSeparator.executed_byteAfter,
    readLE_store32]
  refine ⟨rfl, ?_, ?_⟩
  · simp [word, BitVec.truncate]
    rfl
  · intro a k slot field
    rw [field.read_store, store64, slot.read_store]

/-- The direct separator path records both positions, computes the
main stack depth and rejoins the combined stack check. -/
theorem recordSeparator (mapped : Text.Mapped base separatorCode m)
    (access : Span p.readable (r 2) 1744) (write : Span p.writable (r 2) 1744)
    (aligned : (r 2).toNat % 8 = 0)
    (stack : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (inv : Text.Mapped (base + 0x2aa030#64) coreRV64InverseThree m)
    (read : DataAccess p.readable (base + 0x2aa030#64) 8)
    (start : readLE m (r 9) 8 = a) (finish : readLE m (r 9 + 8) 8 = a + word (24 * n))
    (fits : 24 * n < 2 ^ 63)
    (field : readLE m (r 2 + 80) 8 = data)
    (out : DataAccess p.writable (data + 36) 4)
    (ex : TextAccess p base separatorCode.size) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = base + -4708 ∧ t.mem = separated m (r 2) data (r 23) ∧
      t.regs 12 = word n ∧ t.regs 20 = 0xaaaaaaaaaaaaaaab ∧
      t.regs 25 = r 13 ∧ t.regs 26 = r 14 ∧
      ∀ j, j ∉ [11, 12, 15, 20, 25, 26] → t.regs j = r j) := by
  rw [← BitVec.add_zero base]
  rv_block mapped
  simp only [BitVec.reduceAdd]
  have slot : DataAccess p.writable (r 2 + 48) 8 :=
    Spend.rvSlot write aligned (by decide) (by decide) (by decide)
  refine ⟨⟨sa, by simpa using stack.field 0 8 (by decide)⟩,
    Spend.rvSlot stack sa (by decide) (by decide) (by decide),
    Spend.rvSlot access aligned (by decide) (by decide) (by decide), read,
    Spend.rvSlot access aligned (by decide) (by decide) (by decide), slot, ?_⟩
  have fact := StackMove.inverse inv
  simp only [start, finish, field, fact, count a fits]
  have first : Text.Mapped base separatorCode
      (store64 m (r 2 + 48) (readLE m (r 2 + 208) 8)) := by
    intro i hi
    exact (slot.2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m _).trans (mapped i hi)
  rv_block first
  refine ⟨out, ?_⟩
  have second : Text.Mapped base separatorCode (separated m (r 2) data (r 23)) := by
    intro i hi
    exact (out.2.store_outside (p.protectedCode _ (ex.2.2 i hi)) _ _).trans (first i hi)
  rv_block second
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j11, j12, j15, j20, j25, j26⟩ := hj
  simp [put_apply, j11, j12, j15, j20, j25, j26]

end BtcLean.Impl.ISA.RV64.Eval
