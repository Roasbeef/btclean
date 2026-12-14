import BtcLean.Impl.ISA.RV64.ExecuteEqualStep
import BtcLean.Impl.ISA.RV64.ExecutePopTop

/-!
  # From the RV64 EQUALVERIFY wrapper to the first pop

  Checked claims:
  * The combined handler spills its receiver, record and slice
    pointer, then calls opcodeEqual with its original arguments.
  * opcodeEqual saves its link and receiver, checks the receiver
    and calls nipN with the main stack and index zero.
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


/-- The wrapper stores the link at SP and its arguments above the frame. -/
def verifySpills (m : Memory) (sp link op ptr vm : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 0) link) (sp + 64) ptr)
    (sp + 56) op) (sp + 88) vm

/-- The wrapper's checked call preserves the receiver in x14 and
saves the +54 continuation in the link register. -/
theorem enterEqualVerify
    (mapped : Mapped btcdRV64OpcodeEqualVerifyBase btcdRV64OpcodeEqualVerify m)
    (ex : TextAccess p btcdRV64OpcodeEqualVerifyBase btcdRV64OpcodeEqualVerify.size)
    (safe : DisjointRead sp 96 btcdRV64OpcodeEqualVerifyBase btcdRV64OpcodeEqualVerify.size)
    (write : Span p.writable sp 96) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 48) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 48).toNat) :
    CheckedArrives p ⟨btcdRV64OpcodeEqualVerifyBase, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeEqualBase ∧ t.regs 1 = btcdRV64OpcodeEqualVerifyBase + 54 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 14 = r 14 ∧
      t.mem = verifySpills m sp (r 1) (r 10) (r 11) (r 14)) := by
  rv_block mapped
  rw [stack]
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (by exact decide_eq_true room)]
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
  have data := save.afterStore 8 (r 11) (safe.storeField 64 8 (by decide))
  rv_block data
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have opcode := data.afterStore 8 (r 10) (safe.storeField 56 8 (by decide))
  rv_block opcode
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have receiver := opcode.afterStore 8 (r 14) (safe.storeField 88 8 (by decide))
  rv_block receiver
  exact ⟨_, .refl, rfl, rfl, BitVec.add_zero _, rfl, rfl, rfl⟩


/-- The inner equality handler saves its link, engine and main stack
pointer before reading the first operand. -/
def equalSpills (m : Memory) (sp link vm : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 0) link) (sp + 160) vm) (sp + 112) (vm + 288)

/-- The first removal uses the received engine's main stack, index
zero, and the checked continuation at opcodeEqual +64. -/
theorem enterEqual (mapped : Mapped btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual m)
    (ex : TextAccess p btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual.size)
    (safe : DisjointRead sp 168 btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual.size)
    (write : Span p.writable sp 168) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 120) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 120).toNat)
    (arg : r 14 = vm) (read : DataAccess p.readable vm 1) :
    CheckedArrives p ⟨btcdRV64OpcodeEqualBase, r, m⟩ (fun t =>
      t.pc = btcdRV64NipNBase ∧ t.regs 1 = btcdRV64OpcodeEqualBase + 64 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.regs 11 = 0 ∧
      t.mem = equalSpills m sp (r 1) vm) := by
  rv_block mapped
  rw [stack]
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have save := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block save
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_block save
  simp only [BitVec.reduceAdd, store64, arg]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have receiver := save.afterStore 8 vm (safe.storeField 160 8 (by decide))
  rv_block receiver
  simp only [BitVec.reduceAdd, store64, arg]
  refine ⟨read, Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have main := receiver.afterStore 8 (vm + 288) (safe.storeField 112 8 (by decide))
  rv_block main
  exact ⟨_, .refl, rfl, rfl, BitVec.add_zero _, rfl, rfl, rfl, rfl⟩


end BtcLean.Impl.ISA.RV64.Execute
