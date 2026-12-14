import BtcLean.Impl.ISA.RV64.ExecuteHashStep
import BtcLean.Impl.ISA.RV64.ExecutePopTop

/-!
  # RV64 opcodeHash160 calls nipN

  The handler saves its link below the dispatch frame and
  its engine argument in the caller's spill space.

  Checked claims:
  * The checked handler calls nipN with the main stack and index zero.
  * The visible stores are the link and receiver, and the return
    address points to the error check at offset 60.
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
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}


/-- The nested nipN frame starts 248 bytes below the dispatcher's SP. -/
def hashBase (old : Word) : Word := dispatchBase old + (-248)

/-- The link and receiver are saved at offsets relative to the nested stack pointer. -/
def hashSpills (m : Memory) (sp ra vm : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 136) ra) (sp + 288) vm

/-- With room for the handler, the actual call to nipN supplies
the main-stack header and index zero. -/
theorem hashEnter (mapped : Mapped btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160 m)
    (ex : TextAccess p btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)
    (safe : DisjointRead sp 296 btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)
    (write : Span p.writable sp 296) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 248) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 248).toNat)
    (arg : r 14 = vm) (read : DataAccess p.readable vm 1) :
    CheckedArrives p ⟨btcdRV64OpcodeHash160Base, r, m⟩ (fun t =>
      t.pc = btcdRV64NipNBase ∧ t.regs 1 = btcdRV64OpcodeHash160Base + 60 ∧
      t.regs 2 = sp + 136 ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.regs 11 = 0 ∧
      t.mem = hashSpills m sp (r 1) vm) := by
  rv_block mapped
  rw [stack]
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 1) (safe.storeField 136 8 (by decide))
  rv_block saved
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_block saved
  simp only [BitVec.reduceAdd, store64, arg]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have receiver := saved.afterStore 8 vm (safe.storeField 288 8 (by decide))
  rv_block receiver
  rw [arg]
  exact ⟨read, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
