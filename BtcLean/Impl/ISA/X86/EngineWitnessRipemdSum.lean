import BtcLean.Impl.ISA.X86.EngineWitnessWriteResult
import BtcLean.Impl.ISA.X86.ExecuteRipemdSum

/-!
  # The x86-64 caller invokes RIPEMD-160 Sum

  Checked claims:
  * The wrapper supplies a zero-length slice with capacity 20,
    immediately below the buffered digest.
  * The new CALL overwrites the previous Write link at the same RSP
    and pushes the continuation at Ripemd160 +187.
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

open BtcLean.Impl.ISA.Scan (Framed)
variable {u back t w : State}

/-- The same wrapper prepares a destination slice below the complete
buffered receiver and invokes its linked Sum method. -/
structure SumCall (key : Script.Token) (v s : State) : Prop where
  /-- Checked instructions run from +156 through the new CALL. -/
  path : CheckedTrace permissions v s
  /-- The target is the linked Sum method. -/
  pc : s.pc = btcdAMD64RipemdSumBase
  /-- RSP again points to the method's return link. -/
  top : s.regs 4 = methodBase
  /-- RBP points at the saved frame of Hash160. -/
  base : s.regs 5 = methodBase + 168
  /-- Both thread values survive. -/
  thread : s.regs 14 = 0x6000 ∧ s.fsBase = 0
  /-- The ABI zero vector remains zero. -/
  zero : s.regs 46 = 0 ∧ s.regs 47 = 0
  /-- The receiver is the same object passed to Write. -/
  ctx : s.regs 0 = methodBase + 64
  /-- The destination is the wrapper's local output area. -/
  dest : s.regs 3 = methodBase + 44
  /-- The empty output slice can accept all twenty bytes. -/
  size : s.regs 1 = 0 ∧ s.regs 7 = 20
  /-- The entire pending digest input still matches the selected key. -/
  buffered : Ripemd.Buffered s.mem (s.regs 0) (Sha256.sha256 key.data)
  /-- The new pushed link resumes execution at +187. -/
  link : readLE s.mem (s.regs 4) 8 = btcdAMD64Ripemd160Base + 187
  /-- Preparing the destination cannot change the receiver. -/
  effect : Framed v.mem s.mem methodBase 64

/-- Execution resumes at the real Write return address and calls
Sum with the same buffered digest and exactly 20 bytes of capacity. -/
theorem AfterWrite.invoke (result : AfterWrite m sig signature key u w v)
    (call : WriteCall key t w) :
    ∃ s, SumCall key v s := by
  have image := result.held.code.wrapper
  obtain ⟨_, rsp, rbp, g, tls, z, z', _⟩ := result.abi
  rw [call.top] at rsp
  obtain ⟨_, s, path, pc, sp, bp, th, fs, lo, hi, ctx, dest, len, cap, mem⟩ :=
    invokeSum (r := v.regs) (f := v.flags) (fs := v.fsBase) image.1 image.2.1
      (writable (by decide) (by decide)) rsp (z.trans call.zero.1) (z'.trans call.zero.2)
  rw [← result.pc] at path
  have frame : Framed v.mem s.mem methodBase 64 := by
    rw [mem]
    exact beforeSum_framed _ _
  refine ⟨s, path, pc, sp, bp.trans (rbp.trans call.base),
    ⟨th.trans (g.trans call.thread.1), fs.trans (tls.trans call.thread.2)⟩,
    ⟨lo, hi⟩, ctx, dest, ⟨len, cap⟩, ?_, ?_, frame⟩
  · rw [ctx]
    exact result.buffered.after frame (separate (by decide) (by decide) (by decide))
  rw [sp, mem]
  exact Scan.read_eight _ _ _

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
