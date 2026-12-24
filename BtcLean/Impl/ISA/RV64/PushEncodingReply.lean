import BtcLean.Impl.ISA.RV64.PushEncodingEntry

/-!
  # The return of RV64 pushEncoding

  The routine returns a new buffer that holds the push of the signature.

  Checked claims:
  * The last instructions restore the saved result and go to the saved link.
-/

namespace BtcLean.Impl.ISA.RV64.Push

open BtcLean.Script (pushEncoding)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

/-- The state after the return. -/
structure Reply (p : Permissions) (H : GoHeap) (c : Call) (sig : List UInt8) (m : Memory)
    (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = c.back
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = c.sp + 88
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = c.thread
  /-- The length and the capacity of the push. -/
  size : t.regs 11 = word (pushEncoding sig).length ∧ t.regs 12 = word (pushEncoding sig).length
  /-- The bytes of the push. -/
  bytes : Stored (t.regs 10) (pushEncoding sig) t.mem
  /-- The buffer can be read. -/
  read : Span p.readable (t.regs 10) (pushEncoding sig).length
  /-- The buffer was free. -/
  fresh : ∀ i < (pushEncoding sig).length, ¬H.live m (t.regs 10 + word i)
  /-- The buffer is in use. -/
  live : ∀ i < (pushEncoding sig).length, H.live t.mem (t.regs 10 + word i)
  /-- Only the buffer was taken from the heap. -/
  grown : H.Grown (H.charge (pushEncoding sig).length) m t.mem
  /-- Safe bytes that belong to the caller are unchanged. -/
  kept : ∀ x, H.Safe c.sp m x → c.Spared x → t.mem x = m x

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Call} {sig : List UInt8}
  {m heap out : Memory} {x ptr total : Word} {r : Nat → Word} {s t : State}

/-- The return restores the saved result and goes to the saved link. -/
theorem leave {sp back : Word} (mapped : Mapped btcdRV64PushEncodingBase btcdRV64PushEncoding m)
    (ex : TextAccess p btcdRV64PushEncodingBase btcdRV64PushEncoding.size)
    (read : Span p.readable sp 112) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (link : readLE m sp 8 = back) (even : back &&& ~~~1 = back)
    (head : readLE m (sp + 80) 8 = ptr) (len : readLE m (sp + 64) 8 = total)
    (cap : readLE m (sp + 72) 8 = total) :
    RunToRet (some p) ⟨btcdRV64PushEncodingBase + 300, r, m⟩ (fun t =>
      t.pc = back ∧ t.mem = m ∧ t.regs 2 = sp + 88 ∧ t.regs 27 = r 27 ∧ t.regs 10 = ptr ∧
      t.regs 11 = total ∧ t.regs 12 = total) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64PushEncodingBase
      btcdRV64PushEncoding.size) := Need.some.mpr ex
  rv_block mapped
  rw [stack, link, head, len, cap]
  refine ⟨?_, ?_, ?_, ?_, even, ?_⟩
  · exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)
  · exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)
  · exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)
  · simpa using Spend.rvSlot (off := 0) (n := 8) read aligned (by decide) (by decide)
      (by decide)
  simp

end BtcLean.Impl.ISA.RV64.Push
