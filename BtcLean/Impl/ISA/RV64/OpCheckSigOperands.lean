import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigEnter
import BtcLean.Impl.ISA.RV64.OpCheckSigCall

/-!
  # The operands of the RV64 CHECKSIG opcode on the main stack

  The opcode starts with the public key on top of the main stack and the
  signature below it.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

/-- The state at the first instruction of the opcode, with `d` items below the
two operands. The frame of nipN starts at `low`. -/
structure Operands (p : Permissions) (low main : Word) (c : Call) (keyLen sigLen d : Nat)
    (s : State) : Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = btcdRV64OpcodeCheckSigBase
  /-- The registers of the call. -/
  regs : s.regs 1 = c.back ∧ s.regs 2 = low + 1192 ∧ s.regs 27 = c.thread ∧ s.regs 14 = c.vm
  /-- The return link that the caller has saved. -/
  outer : readLE s.mem (low + 1192) 8 = c.outer
  /-- The code of the opcode and of nipN. -/
  code : (Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig s.mem ∧
      TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size) ∧
    Mapped btcdRV64NipNBase btcdRV64NipN s.mem ∧
      TextAccess p btcdRV64NipNBase btcdRV64NipN.size
  /-- The two frames and the argument slots. -/
  frame : low.toNat % 8 = 0 ∧ Span p.writable low 1240 ∧ Span p.readable low 1240
  /-- The stack guard of the goroutine allows both frames. -/
  guard : DataAccess p.readable (c.thread + 16) 8 ∧
    Clear [(low, 1240), (c.vm + 296, 8)] (c.thread + 16) 8 ∧
    (readLE s.mem (c.thread + 16) 8).toNat < low.toNat
  /-- The engine lies outside the frames. -/
  engine : c.vm.toNat % 8 = 0 ∧ Span p.readable c.vm 440 ∧
    Span p.writable (c.vm + 296) 8 ∧ DisjointRead low 1240 c.vm 440
  /-- The two operands are in the array of the main stack. -/
  bound : d + 2 ≤ c.rows ∧ c.rows < 2 ^ 31
  /-- The header of the main stack. -/
  header : SliceAt s.mem (c.vm + 288) main (word (d + 2)) (word c.rows)
  /-- The public key and the signature. -/
  slices : SliceAt s.mem (StackPush.slot main (d + 1)) c.slices.key (word keyLen)
      (word c.slices.keyCap) ∧
    SliceAt s.mem (StackPush.slot main d) c.slices.sig (word sigLen) (word c.slices.sigCap)
  /-- The two slots of the stack array. -/
  slots : ∀ j, d ≤ j → j ≤ d + 1 → Span p.readable (StackPush.slot main j) 24 ∧
    (StackPush.slot main j).toNat % 8 = 0 ∧
    Clear [(low, 1240), (c.vm + 296, 8)] (StackPush.slot main j) 24

end BtcLean.Impl.ISA.RV64.OpCheckSig
