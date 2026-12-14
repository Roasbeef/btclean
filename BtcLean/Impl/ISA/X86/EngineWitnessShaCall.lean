import BtcLean.Impl.ISA.X86.EngineWitnessDigestFinish
import BtcLean.Impl.ISA.X86.ExecuteShaFrame

/-!
  # Entering crypto/sha256.Sum256 on x86-64

  Checked claims:
  * The original guard word permits the Hash160 frame.
  * The linked prologue and direct CALL retain the exact input
    slice, return link and pointer to the allocated result.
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

variable {t u : State}

/-- The caller entered the actual SHA-256 symbol with the selected
key, having saved the two links and its input and output pointers. -/
structure ShaCall (sig : List UInt8) (signature key : Script.Token) (t u : State) : Prop where
  /-- Every instruction from Hash160 entry through the CALL is checked. -/
  path : CheckedTrace permissions t u
  /-- The new PC is crypto/sha256.Sum256. -/
  pc : u.pc = btcdAMD64Sha256Base
  /-- RSP addresses the new link. -/
  top : u.regs 4 = hashFrame + 160
  /-- RBP addresses the saved base pointer. -/
  base : u.regs 5 = hashFrame + 280
  /-- The goroutine pointer and FS base still identify this thread. -/
  thread : u.regs 14 = 0x6000 ∧ u.fsBase = 0
  /-- The Go ABI zero vector is unchanged. -/
  zero : u.regs 46 = 0 ∧ u.regs 47 = 0
  /-- The public key starts inside the second push. -/
  ptr : u.regs 0 = sliceBase 0xc000 signature.byteSize sig.length key.opcode
  /-- The passed length is exactly the key payload size. -/
  len : u.regs 3 = word key.data.length
  /-- The third argument retains the original capacity. -/
  cap : u.regs 1 = sliceCapacity signature.byteSize sig.length key.opcode
  /-- All writes are the linked prologue and the pushed return address. -/
  memory : u.mem = shaStores t.mem hashFrame (t.regs 5) (t.regs 0)
  /-- The link at RSP points just beyond the SHA-256 call. -/
  link : readLE u.mem (u.regs 4) 8 = btcdAMD64Hash160Base + 48
  /-- The saved RBP links the two caller frames. -/
  saved : readLE u.mem (hashFrame + 280) 8 = hashFrame + 392
  /-- The enclosing handler still has its own return link. -/
  outer : readLE u.mem (hashFrame + 288) 8 = btcdAMD64OpcodeHash160Base + 103
  /-- The key data pointer is also present in the caller's spill slot. -/
  spill : readLE u.mem (hashFrame + 320) 8 = u.regs 0
  /-- The handler's saved result allocation is intact. -/
  result : readLE u.mem (hashFrame + 384) 8 = window 4
  /-- Both overlapping MOVUPS stores cleared the caller's return area. -/
  cleared : ∀ j : Nat, j < 20 → u.mem (hashFrame + 296 + word j) = 0

/-- The real guard and zero vector admit the checked prologue and the
pushed continuation at Hash160 +48. -/
theorem HashAt.toSha
    (run : HashAt m i sig h signature key t) (guard : readLE m (0x6000 + 16) 8 = 0x7000)
    (image : ParserImage permissions live m old 0x6000) :
    ∃ u, ShaCall sig signature key t u := by
  obtain ⟨_, _, _, call⟩ := run.1
  have text := run.2.2.1
  have g := call.thread.1
  have top : readLE t.mem (t.regs 14 + 16) 8 = 0x7000 := by
    rw [g]
    exact (run.2.1 _ _ image.guard image.apart).trans guard
  have write : UserSpan permissions.writable hashFrame 448 := writable (by decide) (by decide)
  obtain ⟨_, u, path, pc, stack, bp, thread, tls, lo, hi, ptr, len, cap, mem⟩ :=
    invokeSha (f := t.flags) (fs := t.fsBase) text.1 text.2.1 write
      (by rw [g]; exact readable (by decide)) (by rw [top]; decide) call.top call.zero.1 call.zero.2
  rw [← call.pc] at path
  obtain ⟨link, base, outer, spill, result, _⟩ :=
    shaStores_saved t.mem hashFrame (t.regs 5) (t.regs 0)
  have back := call.link
  rw [call.top] at back
  refine ⟨u, path, pc, stack, bp, ⟨thread.trans g, tls.trans call.thread.2⟩, ⟨lo, hi⟩,
    ptr.trans call.ptr, len.trans call.len, cap.trans call.cap, mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stack, mem, link]
  · rw [mem, base, call.base]
  · rw [mem, outer, back]
  · rw [mem, spill, ptr]
  · rw [mem, result, call.result]
  · rw [mem]
    exact shaStores_zero _ _ _ _

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
