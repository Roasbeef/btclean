import BtcLean.Impl.ISA.X86.EngineWitnessRipemd
import BtcLean.Impl.ISA.X86.ExecuteRipemdInvoke

/-!
  # The selected x86-64 key enters the linked Write method

  Checked claims:
  * The wrapper takes its normal guard branch and initializes the
    104-byte receiver with the independent RIPEMD-160 words.
  * The second argument contains the exact SHA-256 digest.
    The pointers and caller links remain available after the CALL.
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

/-- The Write and Sum methods receive the same stack pointer. -/
def methodBase : Word := hashFrame - 16

/-- The actual Write arguments and caller footprint at the method entry. -/
structure WriteCall (key : Script.Token) (t w : State) : Prop where
  /-- Checked instructions run from the wrapper entry through CALL. -/
  path : CheckedTrace permissions t w
  /-- The target is the linked Write method. -/
  pc : w.pc = btcdAMD64RipemdWriteBase
  /-- RSP holds the address of the return link. -/
  top : w.regs 4 = methodBase
  /-- The wrapper's base pointer still points to its saved caller. -/
  base : w.regs 5 = methodBase + 168
  /-- The goroutine pointer and FS base survive. -/
  thread : w.regs 14 = 0x6000 ∧ w.fsBase = 0
  /-- The ABI zero vector survives the CALL. -/
  zero : w.regs 46 = 0 ∧ w.regs 47 = 0
  /-- The receiver lies in the wrapper's local frame. -/
  ctx : w.regs 0 = methodBase + 64
  /-- The input points at the earlier vector copy. -/
  src : w.regs 3 = methodBase + 244
  /-- The input slice has length and capacity 32. -/
  size : w.regs 1 = 32 ∧ w.regs 7 = 32
  /-- The five words and both counters are initialized. -/
  init : Ripemd.Initial w.mem (w.regs 0)
  /-- The entire input slice matches the previous digest. -/
  digest : ∀ j (hj : j < (Sha256.sha256 key.data).length),
    w.mem (w.regs 3 + word j) = (Sha256.sha256 key.data)[j].toBitVec
  /-- The CALL pushes the wrapper's +156 continuation. -/
  link : readLE w.mem (w.regs 4) 8 = btcdAMD64Ripemd160Base + 156
  /-- The local frame retains the base pointer of Hash160. -/
  saved : readLE w.mem (methodBase + 168) 8 = hashFrame + 280
  /-- The outer return still leads into Hash160. -/
  outer : readLE w.mem (methodBase + 176) 8 = btcdAMD64Hash160Base + 87
  /-- The original digest input pointer is also spilled. -/
  spill : readLE w.mem (methodBase + 208) 8 = w.regs 3
  /-- All stores stay within the local frame and its caller slots. -/
  effect : Scan.Framed t.mem w.mem methodBase 216

variable {u back t : State}

/-- The reached wrapper invokes Write on the actual selected key
digest, preserving the earlier pointer and return link. -/
theorem RipemdAt.invoke (run : RipemdAt m sig signature key u back t) :
    ∃ w, WriteCall key t w := by
  obtain ⟨_, call, _, code, guard⟩ := run
  have image := code.wrapper
  obtain ⟨w, path, pc, sp, bp, g, fs, lo, hi, obj, src, len, cap, mem, init⟩ :=
    invokeWrite (s := t) (sp := methodBase) image.1 image.2.1
      (writable (by decide) (by decide))
      (by rw [call.thread.1]; exact readable (by decide)) (by rw [guard]; decide)
      call.pc call.top call.zero.1 call.zero.2
  have effect : Scan.Framed t.mem w.mem methodBase 216 := by
    rw [mem]
    exact beforeWrite_framed _ _ _ _
  obtain ⟨link, saved, outer, spill⟩ := beforeWrite_saved t.mem methodBase (t.regs 5) (t.regs 0)
  refine ⟨w, path, pc, sp, bp, ⟨g.trans call.thread.1, fs.trans call.thread.2⟩, ⟨lo, hi⟩,
    obj, src.trans call.ptr, ⟨len.trans call.size.1, cap.trans call.size.2⟩, init,
    ?_, ?_, ?_, ?_, ?_, effect⟩
  · intro j hj
    have away : DisjointRead methodBase 216 (t.regs 0) 32 := by
      rw [call.ptr]
      exact separate (by decide) (by decide) (by decide)
    rw [src]
    exact (effect.byte away (hj.trans_le (Sha256.sha256_length key.data).le)).trans
      (call.digest j hj)
  · rw [sp, mem]
    exact link
  · rw [mem]
    exact saved.trans call.base
  · rw [mem, outer]
    have caller := call.link
    rw [call.top] at caller
    exact caller
  rw [mem, src]
  exact spill

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
