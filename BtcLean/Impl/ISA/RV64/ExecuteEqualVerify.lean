import BtcLean.Impl.ISA.RV64.ExecuteEqualStore
import BtcLean.Impl.ISA.RV64.ExecutePopStack

/-!
  # The RV64 call from OP_EQUALVERIFY into abstractVerify

  Checked claims:
  * A nil opcodeEqual return leads to the verification helper
    with the saved record, engine and error code twenty-one.
  * The helper checks the guard and calls PopBool on that engine.
-/
namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp ra vm g : Word} {s t : State}


variable {op : Word}

/-- The wrapper loads the spilled record and engine and selects the
EQUALVERIFY error number before calling abstractVerify. -/
theorem callVerify (mapped : Mapped btcdRV64OpcodeEqualVerifyBase btcdRV64OpcodeEqualVerify m)
    (ex : TextAccess p btcdRV64OpcodeEqualVerifyBase btcdRV64OpcodeEqualVerify.size)
    (top : r 2 = sp) (nil : r 10 = 0)
    (opcode : readLE m (sp + 56) 8 = op) (recv : readLE m (sp + 88) 8 = vm)
    (first : DataAccess p.readable (sp + 56) 8) (second : DataAccess p.readable (sp + 88) 8) :
    CheckedArrives p ⟨btcdRV64OpcodeEqualVerifyBase + 54, r, m⟩ (fun t =>
      t.pc = btcdRV64AbstractVerifyBase ∧ t.regs 1 = btcdRV64OpcodeEqualVerifyBase + 68 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = op ∧ t.regs 11 = vm ∧
      t.regs 12 = 21 ∧ t.mem = m) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [top, opcode, recv]
  exact ⟨first, second, _, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩

/-- The helper saves its link, opcode pointer and error code. -/
def abstractFrame (m : Memory) (sp link op err : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 0) link) (sp + 80) op) (sp + 96) err

/-- The guarded helper saves the caller's arguments and passes the
main stack of the actual receiver to PopBool at the +54 link. -/
theorem enterVerify (mapped : Mapped btcdRV64AbstractVerifyBase btcdRV64AbstractVerify m)
    (ex : TextAccess p btcdRV64AbstractVerifyBase btcdRV64AbstractVerify.size)
    (safe : DisjointRead sp 104 btcdRV64AbstractVerifyBase btcdRV64AbstractVerify.size)
    (write : Span p.writable sp 104) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 72) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 72).toNat)
    (read : DataAccess p.readable (r 11) 1) :
    CheckedArrives p ⟨btcdRV64AbstractVerifyBase, r, m⟩ (fun t =>
      t.pc = btcdRV64PopBoolBase ∧ t.regs 1 = btcdRV64AbstractVerifyBase + 54 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 11 + 288 ∧
      t.mem = abstractFrame m sp (r 1) (r 10) (r 12)) := by
  rv_block mapped
  rw [stack]
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have save := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block save
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_block save
  simp only [BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have opcode := save.afterStore 8 (r 10) (safe.storeField 80 8 (by decide))
  rv_block opcode
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have error := opcode.afterStore 8 (r 12) (safe.storeField 96 8 (by decide))
  rv_block error
  exact ⟨read, _, .refl, rfl, rfl, BitVec.add_zero _, rfl, rfl, rfl⟩


end BtcLean.Impl.ISA.RV64.Execute
