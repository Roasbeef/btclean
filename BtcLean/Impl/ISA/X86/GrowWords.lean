import BtcLean.Impl.ISA.ConditionalImages
import BtcLean.Impl.ISA.LoopIf
import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.X86.GoInputs
import BtcLean.Impl.ISA.X86.GoNew
import BtcLean.Impl.ISA.X86.Served

/-!
  # runtime.growslice for an array of words on x86-64

  btcd keeps the open conditionals in a slice of `int`. OP_IF and OP_NOTIF call
  growslice when the slice is full. The instructions of growslice stay outside
  the proof, and this contract takes their place. The new capacity stays open
  within a bound. It covers Go's growth rule and the rounding to a size class.

  Checked claims:
  * A routine continues after the call with a new array that starts with the old
    words.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop (Regrown)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- There is room for each array that can follow a full array of `n` words. -/
def WordsRoom (H : GoHeap) (n cost : Nat) (m : Memory) : Prop :=
  ∀ k, n + 1 ≤ k → 5 * n ≤ 4 * k → k ≤ 2 * n + 1024 → cost + H.charge (8 * k) ≤ H.room m

/-- The library serves the append of one word to a full array of `n` words, if
there is room for the new array. It spills its five arguments to the frame of
the caller. -/
def GrowsWords (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (n : Nat) (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 48 btcdAMD64GrowSliceBase btcdAMD64GrowSlice I start s →
    s.regs 3 = word (n + 1) → s.regs 1 = word n → s.regs 7 = 1 → n < 2 ^ 32 →
    s.regs 6 = btcdAMD64IntTypeBase → Mapped btcdAMD64IntTypeBase btcdAMD64IntType s.mem →
    Span p.readable btcdAMD64IntTypeBase btcdAMD64IntType.size →
    Source p H ⟨s.regs 4, depth, 48⟩ s.mem (s.regs 0) (8 * n) →
    WordsRoom H n 0 s.mem →
    Answers lib s fun t => Back s t ∧ t.regs 3 = word (n + 1) ∧ ∃ cap, t.regs 1 = word cap ∧
      Regrown p H (s.regs 0) (t.regs 0) n cap s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 40)] (H.charge (8 * cap)) s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {sp g ret old : Word}
  {depth d cost n : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields} {u : State}
  {post : State → Prop}

/-- A routine appends a word to a full array. -/
theorem Kept.grow (grows : GrowsWords p lib H d)
    (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64GrowSliceBase ret sp g m u)
    (text : Linked p I start (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice))
    (deep : 8 + d ≤ depth) (canonical : ret.toNat < 2 ^ 47)
    (desc : Constant p I start (btcdAMD64IntTypeBase, btcdAMD64IntType)) (at0 : u.regs 0 = old)
    (size : u.regs 3 = word (n + 1) ∧ u.regs 1 = word n ∧ u.regs 7 = 1) (small : n < 2 ^ 32)
    (type : u.regs 6 = btcdAMD64IntTypeBase)
    (source : Source p H ⟨sp, depth, L.top⟩ m old (8 * n))
    (room : WordsRoom H n cost first)
    (avoid : Avoid l [(0, 40)] L.top) (fits : 40 ≤ L.frame)
    (next : ∀ t cap, Runs ret sp g t →
      Kept p H L sp g depth I start first l (cost + H.charge (8 * cap)) t.mem →
      t.regs 3 = word (n + 1) → t.regs 1 = word cap →
      GoOwned p H ⟨sp, depth, L.top⟩ I (t.regs 0) (8 * cap) t.mem →
      Regrown p H old (t.regs 0) n cap m t.mem → Served p lib post t) : Served p lib post u := by
  subst at0
  have some' : 8 ≤ depth := by omega
  have slots : 48 ≤ 8 + L.top := by unfold Layout.top; omega
  have hidden := at_.hidden h.frame some'
  have same := (h.rebase.entered at_ some').same source
  refine (grows n I start u (at_.enter h.frame text deep slots canonical) size.1 size.2.1 size.2.2
    small type (desc.now (at_.frame h.frame some')) desc.1 (h.passes at_ deep slots source)
    fun k more wide le => by
      have := room k more wide le
      have := h.effect.grown.room
      have := hidden.grown.room
      omega).run fun t ⟨back, t3, cap, t1, new, effect⟩ => ?_
  have own : New p H (t.regs 0) (8 * cap) u.mem t.mem :=
    ⟨new.read, new.write, new.free, new.live⟩
  exact next t cap (at_.back back) (h.called at_ some' effect avoid fits) t3 t1
    (own.owned (at_.frame h.frame some'))
    { new with
      free := fun i lt live => new.free i lt (hidden.grown.live _ live)
      copied := fun i lt => (new.copied i lt).trans (same i lt)
      grown := by simpa using hidden.grown.trans new.grown }

end BtcLean.Impl.ISA.X86
