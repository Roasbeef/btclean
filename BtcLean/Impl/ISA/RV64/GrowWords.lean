import BtcLean.Impl.ISA.ConditionalImages
import BtcLean.Impl.ISA.LoopIf
import BtcLean.Impl.ISA.RV64.Call
import BtcLean.Impl.ISA.RV64.Served
import BtcLean.Impl.ISA.SavedStackImages

/-!
  # The RV64 contract for growing an array of words

  btcd keeps the open conditionals in a slice of `int`. OP_IF and OP_NOTIF call
  growslice when the slice is full. The instructions of growslice stay outside
  the proof, and this contract takes their place. The new capacity stays open
  within a bound. It covers Go's growth rule and the rounding to a size class.

  Checked claim: from the entry of growslice, a run continues from every return.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop (Regrown)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The entry condition of growslice for one more word behind a full array of
`n` words. -/
def WordsCall (p : Permissions) (H : GoHeap) (n : Nat) (s : State) : Prop :=
  s.pc = btcdRV64GrowSliceBase ∧ Mapped btcdRV64GrowSliceBase btcdRV64GrowSlice s.mem ∧
    s.regs 1 &&& ~~~1 = s.regs 1 ∧
    (s.regs 11 = word (n + 1) ∧ s.regs 12 = word n ∧ s.regs 13 = 1 ∧ n < 2 ^ 32) ∧
    (s.regs 14 = btcdRV64IntTypeBase ∧ Mapped btcdRV64IntTypeBase btcdRV64IntType s.mem ∧
      Span p.readable btcdRV64IntTypeBase btcdRV64IntType.size) ∧
    (Span (H.Safe (s.regs 2) s.mem) (s.regs 10) (8 * n) ∧ Span p.readable (s.regs 10) (8 * n)) ∧
    (Span p.writable (s.regs 2 + word 8) 40 ∧ Span p.readable (s.regs 2 + word 8) 40) ∧
    DisjointRead (s.regs 2 + word 8) 40 (s.regs 10) (8 * n)

/-- The return of growslice. Only the stack pointer and the goroutine register
are known to survive. Bytes in use outside the records, the unused stack and the
argument space are unchanged. -/
def WordsReply (p : Permissions) (H : GoHeap) (n : Nat) (s t : State) : Prop :=
  t.pc = s.regs 1 ∧ t.regs 2 = s.regs 2 ∧ t.regs 27 = s.regs 27 ∧ t.regs 11 = word (n + 1) ∧
    (∃ cap, t.regs 12 = word cap ∧
      Regrown p H (s.regs 10) (t.regs 10) n cap s.mem t.mem) ∧
    ∀ x, H.Safe (s.regs 2) s.mem x → 40 ≤ (x - (s.regs 2 + word 8)).toNat → t.mem x = s.mem x

/-- There is room for each array that can follow a full array of `n` words. -/
def WordsRoom (H : GoHeap) (n : Nat) (s : State) : Prop :=
  ∀ k, n + 1 ≤ k → 5 * n ≤ 4 * k → k ≤ 2 * n + 1024 → H.charge (8 * k) ≤ H.room s.mem

/-- The library serves the call when there is room for the longer array. -/
structure GrowsWords (p : Permissions) (lib : Library) (H : GoHeap) : Prop where
  /-- An admitted call may be made. -/
  ready : ∀ s n, WordsCall p H n s → WordsRoom H n s →
    lib.ready s
  /-- It has a reply. -/
  some : ∀ s n, WordsCall p H n s → WordsRoom H n s →
    ∃ t, lib.reply s t
  /-- Every reply returns the longer array. -/
  effect : ∀ s t n, WordsCall p H n s → lib.reply s t → WordsReply p H n s t

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {s : State}
  {n : Nat}

/-- A run at the entry of growslice continues from every return. -/
theorem GrowsWords.enter (grow : GrowsWords p lib H) (call : WordsCall p H n s)
    (room : WordsRoom H n s)
    (next : ∀ t, WordsReply p H n s t → Served p lib post t) : Served p lib post s :=
  .call (grow.ready s n call room) (grow.some s n call room) fun t reply =>
    next t (grow.effect s t n call reply)

end BtcLean.Impl.ISA.RV64
