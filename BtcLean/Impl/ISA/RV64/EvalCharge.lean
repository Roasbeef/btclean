import BtcLean.Impl.ISA.Direct
import BtcLean.Impl.ISA.RV64.EvalAfterRead

/-!
  # Counting RV64 Script operations

  In base Script the interpreter charges one operation for every
  opcode above OP_16 before examining the active branch. The count
  occupies a word at offset 72 of the EvalScript frame.

  Checked claims:
  * For every opcode above OP_16 the linked code increments the
    operation count before testing the limit.
  * The 202nd charged operation reaches the error branch.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word extend_small)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base : Word} {n count : Nat}

private theorem addCount (limit : count ≤ 201) :
    ((word count + 1).truncate 32).signExtend 64 = word (count + 1) := by
  rw [show word count + 1 = word (count + 1) from (BitVec.ofNat_add count 1).symm]
  exact extend_small (by omega)

/-- The next operation count occupies the designated stack slot. -/
def charged (m : Memory) (sp : Word) (count : Nat) : Memory :=
  storeLE 8 m (sp + 72) (word (count + 1))

/-- After a successful token read with at most 520 data bytes, an
opcode above OP_16 increments the base-version count. The linked test
selects the error branch exactly when the new count exceeds 201. -/
theorem charge (mapped : Text.Mapped base body m)
    (safe : DisjointRead (r 2) 1744 base body.size)
    (access : Span p.readable (r 2) 1744) (write : Span p.writable (r 2) 1744)
    (aligned : (r 2).toNat % 8 = 0)
    (success : r 10 = 1) (version : r 22 = 0)
    (size : (readLE m (r 2 + 320) 8 - readLE m (r 2 + 312) 8).toNat ≤ 520)
    (op : readLE m (r 2 + 204) 4 = word n) (high : 96 < n) (bound : n ≤ 255)
    (old : readLE m (r 2 + 72) 8 = word count) (limit : count ≤ 201)
    (ex : TextAccess p base body.size) :
    CheckedArrives p ⟨base + 400, r, m⟩ (fun t =>
      t.pc = (if count < 201 then base + 432 else base + 742) ∧
      t.regs 11 = word n ∧ t.mem = charged m (r 2) count ∧
      ∀ j, j ∉ [8, 11, 14, 15] → t.regs j = r j) := by
  have ext := extend_small (n := n) (by omega)
  have gt : ¬ (word n).toInt ≤ (96#64).toInt := by
    rw [Tokenizer.word_signed (by omega)]
    change ¬ (n : Int) ≤ 96
    omega
  rv_block mapped
  rw [success, ite_eq_right (by decide)]
  rv_block mapped
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by simpa using size)]
  rv_block mapped
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rw [version, op, ext, ite_eq_left (by decide)]
  rv_block mapped
  rw [ext, ite_eq_right (by simpa using gt)]
  rv_block mapped
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rw [old, addCount limit]
  have next := mapped.afterStore 8 (word (count + 1)) (safe.storeField 72 8 (by decide))
  rv_block next
  have cmp : (word (count + 1)).toInt ≤ (201 : Word).toInt ↔ count < 201 := by
    rw [Tokenizer.word_signed (by omega)]
    change ((count + 1 : Nat) : Int) ≤ 201 ↔ _
    omega
  simp only [decide_eq_true_eq, cmp, BitVec.reduceAdd]
  refine ⟨_, .refl, rfl, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j8, j11, j14, j15⟩ := hj
  simp [put_apply, j8, j11, j14, j15]

end BtcLean.Impl.ISA.RV64.Eval
