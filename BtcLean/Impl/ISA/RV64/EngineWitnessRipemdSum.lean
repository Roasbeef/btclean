import BtcLean.Impl.ISA.RV64.ExecuteRipemdSum
import BtcLean.Impl.ISA.RV64.EngineWitnessWriteResult

/-!
  # The RV64 RIPEMD-160 Sum arguments

  Checked claims:
  * The linked wrapper reaches Sum after the modeled Write return.
  * The receiver still holds the 32 pending bytes from SHA-256.
  * The new slice has zero length and capacity twenty. Its backing
    interval ends at the first byte of the receiver.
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

/-- The linked wrapper supplies Sum with the buffered digest and a
separate twenty-byte result area it has just cleared. -/
structure SumCall (key : Script.Token) (v s : State) : Prop where
  /-- Checked execution starts at the Write return. -/
  path : CheckedTrace permissions v s
  /-- Sum is entered at the linked method address. -/
  pc : s.pc = btcdRV64RipemdSumBase
  /-- The return link continues after this call. -/
  link : s.regs 1 = btcdRV64Ripemd160Base + 346
  /-- The stack still addresses the wrapper frame. -/
  top : s.regs 2 = methodBase
  /-- The goroutine pointer is intact. -/
  thread : s.regs 27 = 0x6000
  /-- The same receiver is the first argument. -/
  ctx : s.regs 10 = methodBase + 64
  /-- The backing store sits below the digest. -/
  dest : s.regs 11 = methodBase + 44
  /-- The output starts empty and fits one RIPEMD-160 result. -/
  size : s.regs 12 = 0 ∧ s.regs 13 = 20
  /-- The receiver still holds the pending SHA-256 bytes. -/
  buffered : Ripemd.Buffered s.mem (s.regs 10) (Sha256.sha256 key.data)
  /-- The only stores clear the destination bytes. -/
  effect : Framed v.mem s.mem (methodBase + 44) 20

/-- The checked wrapper clears the destination and calls Sum with
the same pending message even after arbitrary private stack changes. -/
theorem AfterWrite.invoke (result : AfterWrite m sig signature key u w v) :
    ∃ s, SumCall key v s := by
  have image := result.held.code.wrapper
  obtain ⟨s, path, pc, link, sp, g, ctx, dest, len, cap, mem⟩ :=
    invokeSum (r := v.regs) (sp := methodBase) image.1 image.2.1
      (outside (by decide) (by decide) image.2.2.1 image.2.2.2)
      (writable (by decide) (by decide)) (by decide) result.top
  rw [← result.pc] at path
  have frame : Framed v.mem s.mem (methodBase + 44) 20 := by
    rw [mem]
    exact shaClearBytes_framed _ _ _ le_rfl
  refine ⟨s, path, pc, link, sp, g.trans result.thread, ctx, dest, ⟨len, cap⟩, ?_, frame⟩
  rw [ctx]
  exact result.buffered.after frame (separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
