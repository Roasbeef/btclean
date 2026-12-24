import BtcLean.Impl.ISA.RV64.OpCheckSigCall

/-!
  # The RV64 CHECKSIG opcode after both pops

  The opcode has saved the key slice and the length of the signature in its
  frame. The signature slice is still in registers.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The registers after both pops. -/
structure Entry (sp : Word) (c : Call) (sigLen : Nat) (s : State) : Prop where
  /-- Execution is after the second pop. -/
  pc : s.pc = btcdRV64OpcodeCheckSigBase + 108
  /-- The base of the frame. -/
  stack : s.regs 2 = sp
  /-- The goroutine. -/
  thread : s.regs 27 = c.thread
  /-- The engine. -/
  engine : s.regs 16 = c.vm
  /-- The signature slice. -/
  slice : s.regs 10 = c.slices.sig ∧ s.regs 11 = word sigLen ∧ s.regs 12 = word c.slices.sigCap

end BtcLean.Impl.ISA.RV64.OpCheckSig
