import BtcLean.Impl.ISA.RV64.EngineWitnessRipemd
import BtcLean.Impl.ISA.RV64.ExecuteRipemdInvoke

/-!
  # The RV64 method call with the SHA-256 input

  Checked claims:
  * Write receives the initialized state and the exact 32 digest bytes.
  * The stack holds the wrapper's link, the enclosing caller's link and
    a copy of the digest slice pointer.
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

/-- Write and Sum use the 168-byte frame allocated by Ripemd160. -/
def methodBase : Word := hashBase old + 16 - 168

/-- These are the Write arguments, return links and live stack slots
established by the linked wrapper on this SHA-256 result. -/
structure WriteCall (key : Script.Token) (t w : State) : Prop where
  /-- Checked execution starts at the wrapper and reaches the call. -/
  path : CheckedTrace permissions t w
  /-- Execution is at the linked Write method. -/
  pc : w.pc = btcdRV64RipemdWriteBase
  /-- The return address continues after the call. -/
  link : w.regs 1 = btcdRV64Ripemd160Base + 254
  /-- The stack pointer addresses the wrapper frame. -/
  top : w.regs 2 = methodBase
  /-- The goroutine pointer is unchanged. -/
  thread : w.regs 27 = 0x6000
  /-- The receiver occupies the final 104 bytes of the frame. -/
  ctx : w.regs 10 = methodBase + 64
  /-- The source still points into the Hash160 caller. -/
  src : w.regs 11 = methodBase + 236
  /-- The slice's length and capacity are both 32. -/
  size : w.regs 12 = 32 ∧ w.regs 13 = 32
  /-- The receiver contains the IV and zero counts. -/
  init : Ripemd.Initial w.mem (w.regs 10)
  /-- The same input bytes are readable. -/
  access : Span permissions.readable (w.regs 11) 32
  /-- Every input byte agrees with Lean's SHA-256 on the selected key. -/
  digest : ∀ j (hj : j < (Sha256.sha256 key.data).length),
    w.mem (w.regs 11 + word j) = (Sha256.sha256 key.data)[j].toBitVec
  /-- The saved return address resumes Hash160. -/
  saved : readLE w.mem (w.regs 2) 8 = btcdRV64Hash160Base + 222
  /-- The enclosing return link resumes the opcode handler. -/
  outer : readLE w.mem (methodBase + 168) 8 = btcdRV64OpcodeHash160Base + 94
  /-- The wrapper saved the original slice address. -/
  spill : readLE w.mem (methodBase + 200) 8 = w.regs 11
  /-- Initializing the digest changes only the frame and caller slots. -/
  effect : Framed t.mem w.mem methodBase 208

/-- The checked call to Write uses the same 32-byte SHA-256 result and
preserves the caller's links. -/
theorem RipemdAt.invoke (run : RipemdAt m sig signature key u back t) :
    ∃ w, WriteCall key t w := by
  obtain ⟨_, call, _, code, guard⟩ := run
  have image := code.wrapper
  obtain ⟨w, path, pc, link, sp, g, obj, src, len, cap, mem, init⟩ :=
    invokeWrite (s := t) (sp := methodBase) image.1 image.2.1
      (outside (by decide) (by decide) image.2.2.1 image.2.2.2)
      (writable (by decide) (by decide)) (by decide) call.stack
      (by rw [call.thread]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [guard]; decide) call.pc
  have effect : Framed t.mem w.mem methodBase 208 := by
    rw [mem]
    exact beforeWrite_framed _ _ _ _
  obtain ⟨saved, outer, spill⟩ := beforeWrite_saved t.mem methodBase (t.regs 1) (t.regs 10)
  refine ⟨w, path, pc, link, sp, g.trans call.thread, obj, ?_,
    ⟨len.trans call.len, cap.trans call.cap⟩, init, ?_, ?_, ?_, ?_, ?_, effect⟩
  · rw [src, call.ptr, call.stack]
    rfl
  · rw [src]
    exact call.access
  · intro j hj
    have gap : DisjointRead methodBase 208 (t.regs 10) 32 := by
      rw [call.ptr, call.stack]
      exact separate (by decide) (by decide) (by decide)
    rw [src]
    exact (effect.byte gap (hj.trans_le (Sha256.sha256_length key.data).le)).trans
      (call.digest j hj)
  · rw [sp, mem, saved, call.link]
  · rw [mem, outer]
    have prior := call.outer
    rw [call.stack] at prior
    exact prior
  rw [mem, spill, src]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
