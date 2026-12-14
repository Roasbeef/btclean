import BtcLean.Impl.ISA.RV64.ExecuteCheckSigStep
import BtcLean.Impl.ISA.RV64.ExecutePopTop

/-!
  # Starting the RV64 CHECKSIG handler

  Checked claims:
  * The actual guard permits the 1,056-byte frame. The first call
    requests the top item from the received engine.
  * The second call uses the same stack after saving the first
    returned slice and checking the nil error.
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

/-- The signature handler saves its link, engine and main stack
pointer before reading the first operand. -/
def checkSpills (m : Memory) (sp link vm : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 0) link) (sp + 1096) vm) (sp + 720) (vm + 288)

/-- The first removal uses the received engine's main stack, index
zero, and the checked continuation at opcodeCheckSig +72. -/
theorem enterCheckSig (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (safe : DisjointRead sp 1104 btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (write : Span p.writable sp 1104) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 1056) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (arg : r 14 = vm) (read : DataAccess p.readable vm 1) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase, r, m⟩ (fun t =>
      t.pc = btcdRV64NipNBase ∧ t.regs 1 = btcdRV64OpcodeCheckSigBase + 72 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.regs 11 = 0 ∧
      t.mem = checkSpills m sp (r 1) vm) := by
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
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
  have receiver := save.afterStore 8 vm (safe.storeField 1096 8 (by decide))
  rv_block receiver
  simp only [BitVec.reduceAdd, store64, arg]
  refine ⟨read, Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have main := receiver.afterStore 8 (vm + 288) (safe.storeField 720 8 (by decide))
  rv_block main
  exact ⟨_, .refl, rfl, rfl, BitVec.add_zero _, rfl, rfl, rfl, rfl⟩

/-- All three words of the key slice are saved before removing the signature. -/
def keySaved (m : Memory) (sp ptr len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 400) cap) (sp + 368) len) (sp + 424) ptr

/-- The checked nil test leads to a second pop from the same stack.
The first pointer and length remain in the handler's frame. -/
theorem callSignaturePop (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (safe : DisjointRead sp 1056 btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (write : Span p.writable sp 1056) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (nil : r 13 = 0)
    (access : DataAccess p.readable (sp + 720) 8) (saved : readLE m (sp + 720) 8 = vm + 288) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 72, r, m⟩ (fun t =>
      t.pc = btcdRV64NipNBase ∧ t.regs 1 = btcdRV64OpcodeCheckSigBase + 94 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.regs 11 = 0 ∧
      t.mem = keySaved m sp (r 10) (r 11) (r 12)) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have capacity := mapped.afterStore 8 (r 12) (safe.storeField 400 8 (by decide))
  rv_block capacity
  rw [stack]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have length := capacity.afterStore 8 (r 11) (safe.storeField 368 8 (by decide))
  rv_block length
  rw [stack]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have first := length.afterStore 8 (r 10) (safe.storeField 424 8 (by decide))
  rv_block first
  rw [stack]
  refine ⟨access, _, .refl, rfl, rfl, stack, rfl, ?_, rfl, rfl⟩
  simp (disch := decide) only [DisjointRead.read_field, saved]
  rfl

end BtcLean.Impl.ISA.RV64.Execute
