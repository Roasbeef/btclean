import BtcLean.Impl.ISA.RV64.EvalDispatch

/-!
  # RV64 OP_NOP dispatch

  The base interpreter enters the jump table with the opcode in
  a1 and a2. The signed displacement for OP_NOP takes it directly
  to the combined stack limit check.

  Checked claims:
  * The loaded table at index 18 points to the stack size test.
  * The indirect jump preserves memory and the interpreter's
    saved state.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {base : Word}

/-- Relative to the loaded dispatch table, the OP_NOP entry has the
linked negative displacement back to the stack limit check. -/
theorem nopOffset (tab : Text.Mapped base coreRV64EvalDispatch m) :
    readLE m (base + BitVec.ofNat 64 (4 * 18)) 4 = 0xffc9a038 := by
  rw [dispatch_offset tab (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- From the base-version entry with OP_NOP, the linked table lookup
goes straight to the combined stack check and only clobbers a3 through a5. -/
theorem jumpNop (code : Text.Mapped base dispatch m)
    (tab : Text.Mapped (base + 0x365c6e#64) coreRV64EvalDispatch m)
    (read : DataAccess p.readable (base + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4)
    (op : r 11 = 97) (ex : TextAccess p base dispatch.size) :
    CheckedArrives p ⟨base + 4, r, m⟩ (fun t =>
      t.pc = base + -858 ∧ t.mem = m ∧
      ∀ j, j ≠ 13 → j ≠ 14 → j ≠ 15 → t.regs j = r j) := by
  have align := Guard.aligned_add (off := -858) ex.1 (by decide)
  rv_block code
  rw [op, ite_eq_right (by decide)]
  rv_block code
  have shifted : ((((97 : Word) + -79).truncate 32).signExtend 64) <<< 32 >>> 30 =
      BitVec.ofNat 64 (4 * 18) := by decide
  rw [shifted, BitVec.add_comm (BitVec.ofNat 64 (4 * 18))]
  simp only [BitVec.reduceAdd, BitVec.reduceNeg]
  refine ⟨read, ?_⟩
  rw [nopOffset tab, BitVec.add_comm _ (base + _), BitVec.add_assoc]
  refine ⟨_, .refl, align, rfl, ?_⟩
  intro j a b c
  simp [put_apply, a, b, c]

end BtcLean.Impl.ISA.RV64.Eval
