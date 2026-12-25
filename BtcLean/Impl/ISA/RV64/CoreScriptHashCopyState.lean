import BtcLean.Impl.ISA.Core.StackRows
import BtcLean.Impl.ISA.RV64.CoreScriptHashState

/-!
  # The state of the stack copy on RV64

  While VerifyScript copies the script stack, it owns the old stack, the new
  outer block and the elements that it has copied so far.

  Checked claims:
  * Stores to the next header and to new blocks keep both stacks.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open CoreSpend hiding Linked
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open StackBlock (spots)

/-- The blocks during the copy. -/
def copyBlocks (out : Word) (cap : Nat) (rows : List StackRow) (new : Word)
    (done : List StackRow) (extra : List (Word × Nat)) : List (Word × Nat) :=
  stackBlocks out cap rows ++ ((new, 24 * rows.length) :: (rowBlocks done ++ extra))

/-- The stack `rows` is being copied to the outer block at `new`. The
elements `done` are finished. The blocks `extra` belong to the next one. -/
structure CopyState {p : Permissions} (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (R : VerifyCall) (mine : List (Word × Nat)) (k : Nat) (m : Memory)
    (vals : List (Word × Nat × Word)) (out : Word) (cap : Nat) (rows : List StackRow)
    (new : Word) (done : List StackRow) (extra : List (Word × Nat)) : Prop where
  /-- The variables and the storage. -/
  state : VerifyState H S base start R mine k m vals (copyBlocks out cap rows new done extra)
  /-- The old stack. -/
  stack : StackVector m (R.sp + 56#64) out cap rows
  /-- The finished elements. -/
  copied : RowsAt m new done
  /-- There are not too many. -/
  few : done.length ≤ rows.length
  /-- They have the contents of the first elements. -/
  same : done.map StackRow.bytes = (rows.take done.length).map StackRow.bytes
  /-- The old headers are aligned. -/
  even : out.toNat % 8 = 0
  /-- So are the new ones. -/
  newEven : new.toNat % 8 = 0

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {out new : Word} {R : VerifyCall}
  {mine extra more rs os : List (Word × Nat)} {k j cap : Nat} {rows done : List StackRow}
  {vals news : List (Word × Nat × Word)}

/-- The place of the next header. -/
def nextHeader (new : Word) (done : List StackRow) : Word × Nat :=
  (new + word (24 * done.length), 24)

/-- It lies in the new outer block. -/
theorem CopyState.header
    (h : CopyState H S base start R mine k m vals out cap rows new done extra)
    (more : done.length < rows.length) : Part (nextHeader new done) (new, 24 * rows.length) := by
  have := h.stack.fits
  have := h.stack.small
  refine Part.at_ (s := (new, 24 * rows.length)) _ 24 ?_
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only
  omega

/-- Both stacks survive these stores. -/
private theorem CopyState.both
    (h : CopyState H S base start R mine k m vals out cap rows new done extra)
    (fixed : VerifyFixed p H lib S base start R) (more : rs ≠ [] → done.length < rows.length)
    (keep : H.Keeps (rs ++ spots R.sp os) m heap)
    (own : ∀ r ∈ rs, Part r (nextHeader new done) ∨ ∃ b ∈ extra, Part r b)
    (gap : ∀ o ∈ os, SlotsApart o (56#64, 24))
    (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216) :
    StackVector heap (R.sp + 56#64) out cap rows ∧ RowsAt heap new done := by
  have few := h.few
  have small := h.stack.small
  have fits := h.stack.fits
  have pairs := List.pairwise_append.mp (List.pairwise_append.mp h.state.work.apart).1
  have tail := List.pairwise_cons.mp pairs.2.1
  have inner := List.pairwise_append.mp tail.2
  have owned (b : Word × Nat) (mem : b ∈ copyBlocks out cap rows new done extra) :
      H.Owned m b.1 b.2 := h.state.owned mem
  have outer : (new, 24 * rows.length) ∈ copyBlocks out cap rows new done extra :=
    List.mem_append_right _ List.mem_cons_self
  -- the ranges are apart from the shared stack and from the kept blocks
  have place (r : Word × Nat) (mem : r ∈ rs) :
      Apart r S ∧ (∀ b ∈ stackBlocks out cap rows, Apart r b) ∧
        Apart r (new, 24 * done.length) ∧ ∀ b ∈ rowBlocks done, Apart r b := by
    rcases own r mem with part | ⟨b, mem', part⟩
    · have before := more (List.ne_nil_of_mem mem)
      have part0 := part.trans (h.header before)
      refine ⟨(h.state.work.away _ (List.mem_append_left _ outer)).mono part0, fun b mem' =>
        ((pairs.2.2 b mem' _ List.mem_cons_self).symm).mono part0, ?_, fun b mem' =>
        (tail.1 b (List.mem_append_left _ mem')).mono part0⟩
      refine Apart.mono (Apart.behind _ ?_ ?_) part <;>
        rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · have mem0 : b ∈ copyBlocks out cap rows new done extra :=
        List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ mem'))
      refine ⟨(h.state.work.away _ (List.mem_append_left _ mem0)).mono part, fun c mem'' =>
        ((pairs.2.2 c mem'' b (List.mem_cons_of_mem _ (List.mem_append_right _ mem'))).symm).mono
          part, ?_, fun c mem'' => ((inner.2.2 c mem'' b mem').symm).mono part⟩
      exact (((tail.1 b (List.mem_append_right _ mem')).symm).mono part).mono_right
        (.head (by omega))
  have slot (o : Word) (n : Nat) (fit : (o + 68496#64).toNat + n ≤ 69216) :
      Part (R.sp + o, n) S := fixed.slot o n fit
  have stacked (r : Word × Nat) (mem : r ∈ spots R.sp os) : Part r S :=
    (R.slots fit r mem).trans fixed.frame.inside
  constructor
  · refine h.stack.keeps keep (h.state.work.owned (r := (R.sp + 56#64, 24))
      ⟨S, List.mem_cons_self, slot _ _ (by decide)⟩)
      (fun b mem => owned b (List.mem_append_left _ mem)) ?_ ?_
    · intro r mem
      rcases List.mem_append.mp mem with mem | mem
      · exact (place r mem).1.mono_right (slot _ _ (by decide))
      · exact spots_apart (os := os) (zs := [(56#64, 24)]) (by simpa using gap) r mem _
          (List.mem_singleton_self _)
    · intro r mem b mem'
      rcases List.mem_append.mp mem with mem | mem
      · exact (place r mem).2.1 b mem'
      · exact h.state.away (stacked r mem) b (List.mem_append_left _ mem')
  · refine h.copied.keeps keep (size := 24 * done.length) le_rfl (by omega)
      ((owned _ outer).head _ (by dsimp only; omega)) ?_
      (fun b mem => owned b (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_left _ mem)))) ?_
    · intro r mem
      rcases List.mem_append.mp mem with mem | mem
      · exact (place r mem).2.2.1
      · exact (h.state.away (stacked r mem) _ outer).mono_right (.head (by omega))
    · intro r mem b mem'
      rcases List.mem_append.mp mem with mem | mem
      · exact (place r mem).2.2.2 b mem'
      · exact h.state.away (stacked r mem) b (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_left _ mem')))

/-- The old stack and the finished elements survive changes to the next
header, to the blocks of the next element and to other slots. -/
theorem CopyState.next
    (h : CopyState H S base start R mine k m vals out cap rows new done extra)
    (fixed : VerifyFixed p H lib S base start R) (more : done.length < rows.length)
    (keep : H.Keeps (rs ++ spots R.sp os) m heap)
    (own : ∀ r ∈ rs, Part r (nextHeader new done) ∨ ∃ b ∈ extra, Part r b)
    (gap : ∀ o ∈ os, SlotsApart o (56#64, 24))
    (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216) :
    StackVector heap (R.sp + 56#64) out cap rows ∧ RowsAt heap new done :=
  h.both fixed (fun _ => more) keep own gap fit

/-- Steps in the frame alone keep both stacks at any time. -/
theorem CopyState.still
    (h : CopyState H S base start R mine k m vals out cap rows new done extra)
    (fixed : VerifyFixed p H lib S base start R) (keep : H.Keeps (spots R.sp os) m heap)
    (gap : ∀ o ∈ os, SlotsApart o (56#64, 24))
    (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216) :
    StackVector heap (R.sp + 56#64) out cap rows ∧ RowsAt heap new done :=
  h.both (rs := []) fixed (fun some => absurd rfl some) keep (by simp) gap fit

/-- Stores to the next header, to new blocks and to other slots keep the
state. -/
theorem CopyState.changes
    (h : CopyState H S base start R mine k m vals out cap rows new done extra)
    (fixed : VerifyFixed p H lib S base start R) (more : done.length < rows.length)
    (keep : Changes (rs ++ spots R.sp os) m heap)
    (own : ∀ r ∈ rs, Part r (nextHeader new done) ∨ ∃ b ∈ extra, Part r b)
    (gap : ∀ o ∈ os, SlotsApart o (56#64, 24))
    (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216) (cells : Cells heap R.sp news) :
    CopyState H S base start R mine k heap news out cap rows new done extra := by
  have inside : ∀ r ∈ rs, ∃ b ∈ copyBlocks out cap rows new done extra, Part r b := by
    intro r mem
    rcases own r mem with part | ⟨b, mem, part⟩
    · exact ⟨_, List.mem_append_right _ List.mem_cons_self, part.trans (h.header more)⟩
    · exact ⟨b, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ mem)),
        part⟩
  have owned : ∀ r ∈ rs ++ spots R.sp os, H.Owned m r.1 r.2 := by
    intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨b, mem, part⟩ := inside r mem
      exact h.state.work.owned ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩
    · exact h.state.work.owned ⟨S, List.mem_cons_self,
        (R.slots fit r mem).trans fixed.frame.inside⟩
  obtain ⟨stack, copied⟩ := h.next fixed more (.changes keep owned) own gap fit
  exact ⟨h.state.changes fixed keep inside fit cells, stack, copied, h.few, h.same, h.even,
    h.newEven⟩

/-- The place of a header is aligned. -/
theorem header_even {x : Word} (even : x.toNat % 8 = 0) (n : Nat) :
    (x + word (24 * n)).toNat % 8 = 0 := by
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.RV64.CoreScriptHash
