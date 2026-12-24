import BtcLean.Impl.ISA.RV64.RemovalSite
import BtcLean.Impl.ISA.Spend.RowPass

/-!
  # The return of RV64 removeSignature

  The routine calls findAndDelete with the push of the signature. It returns
  the resulting slice and whether the script became shorter. This module also
  gives these last instructions as blocks.
-/

namespace BtcLean.Impl.ISA.RV64.Removal

open BtcLean.Script (pushEncoding findAndDelete)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.Deletion (Stored)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Call} {code sig : List UInt8}
  {m heap : Memory} {x sp src len cap back : Word} {r : Nat → Word} {s t : State} {cost : Nat}

/-- The routine loads its saved script slice and calls findAndDelete with the
push in the second slice. -/
theorem callFind (mapped : Mapped btcdRV64RemoveSignatureBase btcdRV64RemoveSignature m)
    (ex : TextAccess p btcdRV64RemoveSignatureBase btcdRV64RemoveSignature.size)
    (read : Span p.readable sp 96) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (one : readLE m (sp + 64) 8 = src) (two : readLE m (sp + 72) 8 = len)
    (three : readLE m (sp + 80) 8 = cap) :
    CheckedArrives p ⟨btcdRV64RemoveSignatureBase + 68, r, m⟩ (fun t =>
      t.pc = btcdRV64FindAndDeleteBase ∧ t.regs 1 = btcdRV64RemoveSignatureBase + 84 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = src ∧ t.regs 11 = len ∧
      t.regs 12 = cap ∧ t.regs 13 = r 10 ∧ t.regs 14 = r 11 ∧ t.mem = m) := by
  rv_block mapped
  rw [stack]
  refine ⟨?_, ?_, ?_, _, .refl, rfl, rfl, stack, rfl, one, two, three, rfl, rfl, rfl⟩ <;>
    exact Spend.rvSlot read aligned (by decide) (by decide) (by decide)

/-- The routine compares the lengths and returns to the saved link. -/
theorem leave (mapped : Mapped btcdRV64RemoveSignatureBase btcdRV64RemoveSignature m)
    (ex : TextAccess p btcdRV64RemoveSignatureBase btcdRV64RemoveSignature.size)
    (read : Span p.readable sp 96) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (link : readLE m sp 8 = back) (even : back &&& ~~~1 = back) :
    RunToRet (some p) ⟨btcdRV64RemoveSignatureBase + 84, r, m⟩ (fun t =>
      t.pc = back ∧ t.mem = m ∧ t.regs 2 = sp + 56 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64RemoveSignatureBase
      btcdRV64RemoveSignature.size) := Need.some.mpr ex
  rv_block mapped
  rw [stack, link]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_, even, ?_⟩
  · simpa using Spend.rvSlot (off := 0) (n := 8) read aligned (by decide) (by decide)
      (by decide)
  simp

/-- The state after the return. -/
structure Answer (p : Permissions) (H : GoHeap) (c : Call) (code result : List UInt8)
    (cost : Nat) (m : Memory) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = c.back
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = c.sp + 56
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = c.thread
  /-- The result is not longer than the script. -/
  short : result.length ≤ code.length
  /-- The result length. -/
  len : t.regs 11 = word result.length
  /-- The result bytes. -/
  bytes : Stored (t.regs 10) result t.mem
  /-- The result fits its capacity, which is a valid Go slice capacity. -/
  room : ∃ cap, t.regs 12 = word cap ∧ result.length ≤ cap ∧ cap < 2 ^ 63
  /-- The result stays in place while the caller goes on. -/
  own : Span (c.area.Input p H t.mem) (t.regs 10) result.length
  /-- The result starts at the script itself, or it was free before. -/
  origin : t.regs 10 = c.src ∨ ∀ i < result.length, ¬H.live m (t.regs 10 + word i)
  /-- Only the stack area changed, and at most the cost was taken from the
  heap. -/
  step : c.area.Step H cost m t.mem
  /-- The slot of the caller's own link is unchanged. -/
  link : ∀ i < 8, t.mem (c.sp + word (56 + i)) = m (c.sp + word (56 + i))

end BtcLean.Impl.ISA.RV64.Removal
