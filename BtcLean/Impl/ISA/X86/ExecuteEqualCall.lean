import BtcLean.Impl.ISA.X86.ExecuteHandlerEntry
import BtcLean.Impl.ISA.X86.ExecuteEqualCheck

/-!
  # Calling the x86-64 OP_EQUALVERIFY handler

  Checked claims:
  * Opcode 136 selects the actual dispatcher branch and its direct
    call places the continuation on the stack.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {old data g : Word} {slots size n : Nat} {live : Word → Prop} {heap : Memory}
    {s t : State} {pk : List UInt8}
variable {u w : State} {bytes sig rest : List UInt8} {pos start cap count : Nat}
  {bp ra pair alt script sigCap index ordinal : Word} {token : Script.Token}

/-- The OP_EQUALVERIFY slot points to its linked dispatcher branch. -/
theorem equalVerifyTarget : Opcode.target 136 = btcdAMD64DispatchOpcodeBase + 1515 := by
  decide +kernel

/-- The dispatcher calls opcodeEqualVerify with the opcode record,
nil data slice and receiver, saving the continuation on the stack. -/
theorem callEqualVerify (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (write : UserSpan p.writable sp 148) (top : r 4 = sp + 136) :
    CheckedArrives p ⟨btcdAMD64DispatchOpcodeBase + 1515, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeEqualVerifyBase ∧ t.regs 4 = sp + 128 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 3 ∧ t.regs 3 = r 1 ∧ t.regs 1 = r 7 ∧ t.regs 7 = r 6 ∧ t.regs 6 = r 0 ∧
      t.mem = storeLE 8 m (sp + 128) (btcdAMD64DispatchOpcodeBase + 1541)) := by
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
