import BtcLean.Impl.ISA.RV64.EngineWitnessSumEntry

/-!
  # The RV64 response at the RIPEMD-160 Sum entry

  Sum uses the pending input read from the receiver and appends to
  the supplied empty slice. This is a modeled primitive response.

  Checked claims:
  * The actual counts and caller arguments enable the reply.
  * The reply uses only machine state and private scratch.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)


variable {t w : State}

variable {v s out : State}

/-- Read the pending message, write the digest and spill the output
slice pointer, length and capacity in the caller's three slots. -/
def sumEffect (scratch : Memory) (s : State) : Memory :=
  methodHeap scratch (Ripemd.sum s.mem (s.regs 10) (s.regs 11))
    (s.regs 2 + 16) (s.regs 11) (s.regs 12) (s.regs 13)

/-- The modeled Sum response appends twenty bytes to the empty slice
with capacity twenty and returns its original backing address. -/
def sumReply (scratch : Memory) (s : State) : Option State :=
  if s.pc = btcdRV64RipemdSumBase ∧ s.regs 1 = btcdRV64Ripemd160Base + 346 ∧
      s.regs 2 = methodBase ∧ s.regs 12 = 0 ∧ s.regs 13 = 20 ∧
      readLE s.mem (s.regs 10 + 88) 8 = 32 ∧ readLE s.mem (s.regs 10 + 96) 8 = 32 then
    some (methodReturn s (sumEffect scratch s) (s.regs 11) 20 (s.regs 13))
  else none

/-- Every reached call admits the modeled response for arbitrary scratch. -/
theorem SumCall.reply (call : SumCall key v s) (scratch : Memory) :
    sumReply scratch s = some (methodReturn s (sumEffect scratch s) (s.regs 11) 20 (s.regs 13)) :=
  ite_eq_left ⟨call.pc, call.link, call.top, call.size.1, call.size.2,
    call.buffered.1.2.2.2.2.2⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
