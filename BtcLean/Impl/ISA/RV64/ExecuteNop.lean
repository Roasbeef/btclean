import BtcLean.Impl.ISA.RV64.ExecuteSecondToken

/-!
  # The counted OP_NOP path in RV64 Execute

  OP_NOP is the first byte above OP_16. The opcode method now
  increments the operation counter and tests the resulting count.

  Checked claims:
  * OP_NOP passes the disabled and reserved opcode checks.
  * The linked count update from zero to one passes the operation limit.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp vm main val ra : Word}

/-- The linked disabled and reserved opcode comparisons pass OP_NOP. -/
theorem nopOpcode (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (read : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = 97) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + 48, r, m⟩ (fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + 334 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 5 = 97 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.mem = m) := by
  rv_block mapped
  refine ⟨read, ?_⟩
  rw [byte]
  rw [ite_eq_right (by decide)]
  iterate 7 rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- OP_NOP increases a zero operation count to one on the legacy
path and the live record passes the code separator comparison. -/
theorem countNop (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (safe : DisjointRead vm 440 btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440)
    (align : vm.toNat % 8 = 0) (recordRead : DataAccess p.readable (r 11) 1)
    (apart : DisjointRead vm 440 (r 11) 1) (byte : readLE m (r 11) 1 = 97)
    (ptr : r 10 = vm) (op : r 5 = 97) (context : readLE m (vm + 424) 8 = 0)
    (count : readLE m (vm + 376) 8 = 0) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + 334, r, m⟩ (fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + 532 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = vm ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.mem = storeLE 8 m (vm + 376) 1) := by
  rv_block mapped
  rw [ptr, context]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [op, ite_eq_right (by decide)]
  rv_block mapped
  simp only [ptr, count, store64]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 1 (safe.storeField 376 8 (by decide))
  rv_block image
  rv_block image
  refine ⟨recordRead, ?_⟩
  erw [(apart.storeField 376 8 (by decide)).read_store, byte, ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl, ptr, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
