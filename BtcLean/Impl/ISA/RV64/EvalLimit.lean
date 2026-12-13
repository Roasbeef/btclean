import BtcLean.Impl.ISA.RV64.StackMoveEntry
import BtcLean.Impl.ISA.RegionLiteral
import BtcLean.Impl.ISA.RV64.EvalCursor

/-!
  # Core RV64 combined stack limit

  EvalScript counts 24-byte vectors by shifting the byte distance right
  by three and multiplying by the inverse of three modulo 2^64.

  Checked claims:
  * Each count is exact whenever the byte distance fits a signed word.
  * The linked comparison branches on the sum of both stack lengths.
  * Exhaustion with balanced conditionals reaches the success path.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

private def window := isa_region coreRV64EvalScript 460 64

/-- The combined stack limit and the cursor and conditional tests after it. -/
def limitCode := window.val

/-- The stack limit check starts at offset 460 of the pinned interpreter. -/
theorem limitCode_eq : limitCode = region coreRV64EvalScript 460 64 := window.property

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base a b : Word} {n k : Nat}

/-- A nonnegative signed byte distance of 24 times the element count
yields the original count after the shift and multiply. -/
theorem count (a : Word) (fits : 24 * n < 2 ^ 63) :
    (a + BitVec.ofNat 64 (24 * n) - a).sshiftRight 3 * 0xaaaaaaaaaaaaaaab =
      BitVec.ofNat 64 n := by
  have clear : (BitVec.ofNat 64 (24 * n)).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have shifted : (BitVec.ofNat 64 (24 * n)).sshiftRight 3 = BitVec.ofNat 64 (n * 3) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sshiftRight_of_msb_false clear, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.add_comm, BitVec.add_sub_cancel, shifted, BitVec.ofNat_mul, BitVec.mul_assoc,
    show BitVec.ofNat 64 3 * 0xaaaaaaaaaaaaaaab = 1#64 by decide, BitVec.mul_one]

/-- The limit test preserves memory and all registers outside its scratch set. -/
def Tested (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.mem = m ∧ ∀ j, j ∉ [12, 14, 15, 20, 25, 26] → t.regs j = r j

/-- Both counts are exact at the linked comparison. The overflow branch
is taken precisely when the two stacks contain more than 1000 elements. -/
theorem limit (mapped : Text.Mapped base limitCode m)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (stack : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (inv : Text.Mapped (base + 0x2ab2ac#64) coreRV64InverseThree m)
    (read : DataAccess p.readable (base + 0x2ab2ac#64) 8)
    (start : readLE m (r 9) 8 = a) (finish : readLE m (r 9 + 8) 8 = a + BitVec.ofNat 64 (24 * n))
    (alt : readLE m (r 2 + 336) 8 = b)
    (last : readLE m (r 2 + 344) 8 = b + BitVec.ofNat 64 (24 * k))
    (mainFits : 24 * n < 2 ^ 63) (altFits : 24 * k < 2 ^ 63)
    (ex : TextAccess p base limitCode.size) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = (if 1000 < n + k then base + 5148 else base + 48) ∧ Tested r m t) := by
  rw [← BitVec.add_zero base]
  rv_block mapped
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot stack sa (by decide) (by decide) (by decide),
    ⟨sa, by simpa using stack.field 0 8 (by decide)⟩, read,
    Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  have factor := StackMove.inverse inv
  simp only [start, finish, alt, last, factor, count a mainFits, count b altFits,
    ← BitVec.ofNat_add, BitVec.toNat_ofNat, show (1000 : Word).toNat = 1000 by rfl,
    Nat.mod_eq_of_lt (show k + n < 2 ^ 64 by omega), decide_eq_true_eq]
  by_cases many : 1000 < n + k
  case' pos =>
    rw [ite_eq_right (by omega), ite_eq_left many]
    rv_block mapped
  case' neg => rw [ite_eq_left (by omega), ite_eq_right many]
  all_goals
    refine ⟨_, .refl, rfl, rfl, ?_⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨j12, j14, j15, j20, j25, j26⟩ := hj
    simp [put_apply, j12, j14, j15, j20, j25, j26]

/-- The loop increments the opcode position as a signed word, leaving
every other register except a5 unchanged. -/
def Advanced (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.mem = m ∧ t.regs 23 = ((r 23 + 1).truncate 32).signExtend 64 ∧
  ∀ j, j ≠ 15 → j ≠ 23 → t.regs j = r j

/-- With another byte the interpreter starts the next iteration. At the end
it branches to the unclosed conditional handler or the successful exit. -/
theorem advance (mapped : Text.Mapped base limitCode m)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (ex : TextAccess p base limitCode.size) :
    CheckedArrives p ⟨base + 48, r, m⟩ (fun t =>
      t.pc = (if (readLE m (r 2 + 208) 8).toNat < (r 27).toNat then base + -88
        else if readLE m (r 2 + 96) 8 = 0 then base + 10662 else base + 64) ∧
      Advanced r m t) := by
  rv_block mapped
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  simp only [decide_eq_true_eq]
  split
  case' isFalse =>
    rv_block mapped
    refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
    by_cases balanced : readLE m (r 2 + 96) 8 = 0
    case' pos =>
      rw [ite_eq_right (by simpa using balanced), ite_eq_left balanced]
      rv_block mapped
    case' neg => rw [ite_eq_left (by simpa using balanced), ite_eq_right balanced]
  all_goals
    refine ⟨_, .refl, rfl, rfl, rfl, ?_⟩
    intro j a b
    simp [put_apply, a, b]

/-- A stack within the size limit, an empty alternate stack, a final
cursor and balanced conditionals lead to the successful exit. -/
theorem exhausted (mapped : Text.Mapped base limitCode m)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (stack : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (inv : Text.Mapped (base + 0x2ab2ac#64) coreRV64InverseThree m)
    (read : DataAccess p.readable (base + 0x2ab2ac#64) 8)
    (start : readLE m (r 9) 8 = a) (finish : readLE m (r 9 + 8) 8 = a + BitVec.ofNat 64 (24 * n))
    (alt : readLE m (r 2 + 336) 8 = 0) (last : readLE m (r 2 + 344) 8 = 0)
    (size : n ≤ 1000) (final : readLE m (r 2 + 208) 8 = r 27)
    (balanced : readLE m (r 2 + 96) 8 = 0) (ex : TextAccess p base limitCode.size) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = base + 10662 ∧ t.mem = m ∧ t.regs 2 = r 2 ∧ t.regs 3 = r 3 ∧
      t.regs 4 = r 4 ∧ t.regs 19 = r 19) := by
  have endAlt : readLE m (r 2 + 344) 8 = 0 + BitVec.ofNat 64 (24 * 0) := last
  obtain ⟨⟨pc, rs, out⟩, trace, addr, same, kept⟩ :=
    limit mapped access aligned stack sa inv read start finish alt endAlt (by omega) (by decide) ex
  dsimp only at addr same kept
  rw [ite_eq_right (by omega)] at addr
  subst pc out
  have sp := kept 2 (by decide)
  obtain ⟨t, run, atExit, mem, _, regs⟩ :=
    advance (r := rs) mapped (sp.symm ▸ access) (sp.symm ▸ aligned) ex
  rw [sp, final, kept 27 (by decide), ite_eq_right (by omega), balanced,
    ite_eq_left rfl] at atExit
  refine ⟨t, trace.trans run, atExit, mem, ?_, ?_, ?_, ?_⟩
  all_goals exact (regs _ (by decide) (by decide)).trans (kept _ (by decide))

end BtcLean.Impl.ISA.RV64.Eval
