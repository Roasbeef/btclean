import BtcLean.Impl.ISA.X86.EngineWitnessSumEntry

/-!
  # Reply to the reached amd64 RIPEMD-160 Sum method

  Checked claims:
  * The response computes the digest from the actual receiver.
  * The reached wrapper arguments and link select this reply.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

variable {s : State}

/-- The service writes the twenty digest bytes to the supplied
output slice and spills its three arguments above the return link. -/
def sumEffect (scratch : Memory) (s : State) : Memory :=
  methodHeap scratch (Ripemd.sum s.mem (s.regs 0) (s.regs 3))
    (s.regs 4) 16 (s.regs 3) (s.regs 1) (s.regs 7)

/-- The modeled method answers the linked call for a single
32-byte buffered message and a twenty-byte output allocation. -/
def sumReply (scratch : Memory) (s : State) : Option State :=
  if s.pc = btcdAMD64RipemdSumBase ∧
      readLE s.mem (s.regs 4) 8 = btcdAMD64Ripemd160Base + 187 ∧
      s.regs 1 = 0 ∧ s.regs 7 = 20 ∧
      readLE s.mem (s.regs 0 + 88) 8 = 32 ∧ readLE s.mem (s.regs 0 + 96) 8 = 32 then
    some (methodReturn s (sumEffect scratch s) (s.regs 3) 20 (s.regs 7))
  else none

/-- The reached return address, destination and counters select
the modeled reply for arbitrary lower-stack contents. -/
theorem SumCall.reply (call : SumCall key v s) (scratch : Memory) :
    sumReply scratch s = some (methodReturn s (sumEffect scratch s) (s.regs 3) 20 (s.regs 7)) :=
  ite_eq_left ⟨call.pc, call.link, call.size.1, call.size.2, call.buffered.1.2.2.2.2.2⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
