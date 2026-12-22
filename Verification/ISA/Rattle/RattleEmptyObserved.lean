import RattleEmptyResume
import RattleBoxObserved

/-!
  # The empty result as read by the dispatcher

  Checked claims:
  * The processor returns to the dispatcher with both error words clear.
  * The main stack in physical memory has one item whose three Go slice words are zero.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.Btcd.RiscV (readLE_store64 DisjointRead)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.EngineWitness (window separate)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.EngineWitness (permissions readable writable)
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

variable {m : Memory} {sig : List UInt8} {key : BtcLean.Script.Token}
  {a s t : State} {flags : BtcLean.Script.Flags}
open _root_.X86.Decode (Dialect)

variable {h : List UInt8} {e z f : State}

/-- The processor has returned from the opcode handler with a nil
error interface and a single false item on the main Script stack.
The depth, capacity and three zero words are read from physical RAM. -/
def EmptyObserved (a : State) (bias : Nat) (ram : Contents) (q : Regs) : Prop :=
  q.rip = btcdAMD64DispatchOpcodeBase + 2543 ∧
    q.gpr.get .rsp = NewEngine.child RV64.EngineWitness.old + (-64) ∧
    q.gpr.get .rbp = a.regs 5 ∧ q.gpr.get .r14 = 0x6000 ∧
    q.gpr.get .rax = 0 ∧ q.gpr.get .rbx = 0 ∧
    ramWord bias ram (window 0 + 288) = window 2 ∧
    ramWord bias ram (window 0 + 296) = 1 ∧
    ramWord bias ram (window 0 + 304) = 1003 ∧
    ramWord bias ram (window 2) = 0 ∧ ramWord bias ram (window 2 + 8) = 0 ∧
    ramWord bias ram (window 2 + 16) = 0

/-- Physical reads recover the updated stack slice and the empty item
from the same RAM that holds the handler's dispatch return state. -/
theorem observe_empty {bias : Nat} {initial q : Regs} {ram : Contents}
    (origin : SigOrigin a e (btcdFlagArgument flags)) (stored : SigStored a e f)
    (real : Realizes false bias initial f ram q) :
    EmptyObserved a bias ram q := by
  obtain ⟨bytes, _, _, pc, regs, _⟩ := real
  obtain ⟨⟨data, depth, cap⟩, ptr, len, size⟩ := SigStoredAt.fieldsWith stored origin
  obtain ⟨_, back, sp, bp, g, _, _, _, ax, bx, _⟩ := id stored
  refine ⟨pc.trans back, (regs .rsp (by decide)).trans sp, (regs .rbp (by decide)).trans bp,
    (regs .r14 (by decide)).trans g, (regs .rax (by decide)).trans ax,
    (regs .rbx (by decide)).trans bx, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [bytes.word (readable (by decide))]
  · simpa using data
  · simpa [BitVec.add_assoc] using depth
  · simpa [BitVec.add_assoc] using cap
  · simpa using ptr
  · exact len
  exact size

#assert_axioms observe_empty

end BtcLean.Impl.ISA.X86.Rattle
