import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.X86.GoElement
import BtcLean.Impl.ISA.X86.GoNew
import BtcLean.Impl.ISA.X86.GoStage

/-!
  # runtime.growslice called from x86-64 code

  btcd appends the redeem script to the list of scripts. The list has room for
  two slice headers, so append asks for a longer array. The contract covers
  this call only.

  Checked claims:
  * A routine continues after the call with a new array. It starts with the two
    old headers and has room for four.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves the append of one slice header to a full list of two,
if there is room for the new array. It spills its five arguments to the frame of
the caller. -/
def Grows (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 48 btcdAMD64GrowSliceBase btcdAMD64GrowSlice I start s →
    s.regs 3 = word 3 → s.regs 1 = word 2 → s.regs 7 = 1 →
    s.regs 6 = GoElement.bytes.base →
    Mapped GoElement.bytes.base GoElement.bytes.image s.mem →
    Span p.readable GoElement.bytes.base GoElement.bytes.image.size →
    Source p H ⟨s.regs 4, depth, 48⟩ s.mem (s.regs 0) 48 →
    H.charge 96 ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ t.regs 3 = word 3 ∧ t.regs 1 = word 4 ∧
      New p H (t.regs 0) 96 s.mem t.mem ∧ (t.regs 0).toNat % 8 = 0 ∧
      (∀ i, i < 48 → t.mem (t.regs 0 + word i) = s.mem (s.regs 0 + word i)) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 40)] (H.charge 96) s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {sp g ret old : Word}
  {depth d cost : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields} {u : State}
  {post : State → Prop}

/-- A routine appends to the list. -/
theorem grow_call (grows : Grows p lib H d)
    (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64GrowSliceBase ret sp g m u)
    (text : Linked p I start (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice))
    (deep : 8 + d ≤ depth) (canonical : ret.toNat < 2 ^ 47)
    (desc : Constant p I start (GoElement.bytes.base, GoElement.bytes.image))
    (at0 : u.regs 0 = old) (size : u.regs 3 = word 3 ∧ u.regs 1 = word 2 ∧ u.regs 7 = 1)
    (type : u.regs 6 = GoElement.bytes.base)
    (source : Source p H ⟨sp, depth, L.top⟩ m old 48)
    (room : cost + H.charge 96 ≤ H.room first) (avoid : Avoid l [(0, 40)] L.top)
    (fits : 40 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t →
      Kept p H L sp g depth I start first l (cost + H.charge 96) t.mem →
      t.regs 3 = word 3 → t.regs 1 = word 4 →
      GoOwned p H ⟨sp, depth, L.top⟩ I (t.regs 0) 96 t.mem → New p H (t.regs 0) 96 first t.mem →
      (t.regs 0).toNat % 8 = 0 →
      (∀ i, i < 48 → t.mem (t.regs 0 + word i) = m (old + word i)) →
      Served p lib post t) : Served p lib post u := by
  subst at0
  have some' : 8 ≤ depth := by omega
  have slots : 48 ≤ 8 + L.top := by unfold Layout.top; omega
  have hidden := at_.hidden h.frame some'
  refine (grows I start u (at_.enter h.frame text deep slots canonical) size.1 size.2.1 size.2.2
    type (desc.now (at_.frame h.frame some')) desc.1 (h.passes at_ deep slots source) (by
      have := h.effect.grown.room
      have := hidden.grown.room
      omega)).run fun t ⟨back, t3, t1, new, even, copy, effect⟩ => ?_
  refine next t (at_.back back) (h.called at_ some' effect avoid fits) t3 t1
    (new.owned (at_.frame h.frame some')) (new.before (h.effect.grown.trans hidden.grown)) even
    fun i lt => (copy i lt).trans ?_
  exact (h.rebase.entered at_ some').same source i lt

end BtcLean.Impl.ISA.X86.PayToHash
