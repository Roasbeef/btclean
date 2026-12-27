import BtcLean.Impl.ISA.RV64.CoreEvalAltState
import BtcLean.Impl.ISA.RV64.CoreEvalRegrown
import BtcLean.Impl.ISA.RV64.CoreEvalStackOpcode
import BtcLean.Impl.ISA.RV64.CoreEvalTop

/-!
  # A copy to a full alternative stack on RV64

  OP_TOALTSTACK uses the same growing insertion as the pushes to the main
  stack. The vector to be copied is the top element of the main stack.

  Checked claims:
  * `Between.altGrow`: after the insertion the state is in place with one
    more element on the alternative stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open BtcLean.Script (ExecState)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell back : Word} {E : EvalCall}
  {mine rs os : List (Word × Nat)} {k j : Nat} {front : List StackRow} {row : StackRow}
  {s : ExecState} {L : Layout} {g : Nat → Word} {u : State} {post : State → Prop}

/-- The header and the contents of the top element lie in blocks of the main
stack. -/
private theorem Between.topParts (h : Between H S base start E mine k m s L)
    (rows : L.rows = front ++ [row]) :
    (∃ b ∈ L.blocks, Part (nextPlace L.out front, 24) b) ∧
      (row.bytes = [] ∨ ∃ b ∈ L.blocks, Part (row.ptr, row.bytes.length) b) := by
  have fits := h.stage.stack.fits
  have at_ := h.stage.stack.rows front.length (by simp [rows])
  have same : L.rows[front.length]'(by simp [rows]) = row := by simp [rows]
  rw [same] at at_
  rw [rows, List.length_append, List.length_singleton] at fits
  obtain ⟨b, mem, part⟩ := h.stage.stack.header (i := front.length) (by omega)
  refine ⟨⟨b, by simp [Layout.blocks, stageBlocks, stackBlocks, mem], part⟩, ?_⟩
  refine or_iff_not_imp_left.mpr fun some => ?_
  obtain ⟨q, mem', part'⟩ := ByteVector.inside at_ some
  have := row_block (out := L.out) (cap := L.cap) (rows := L.rows) (row := row)
    (by simp [rows]) mem'
  exact ⟨q, by simp [Layout.blocks, stageBlocks, this], part'⟩

/-- The top element of the main stack is apart from the shared stack and from
the alternative stack. -/
theorem Between.altItem (h : Between H S base start E mine k m s L)
    (rows : L.rows = front ++ [row])
    (inside : ∀ r ∈ rs, Part r S ∨ ∃ b ∈ L.altBlocks, Part r b) :
    ∀ r ∈ rs, Apart r (nextPlace L.out front, 24) ∧ Apart r (row.ptr, row.bytes.length) := by
  have away {b : Word × Nat} (mem : b ∈ L.blocks) : ∀ r ∈ rs, Apart r b := by
    intro r mem'
    rcases inside r mem' with part | ⟨q, own, part⟩
    · exact ((h.stage.work.away b (List.mem_append_left _ mem)).mono_right part).symm
    · exact ((List.pairwise_append.mp h.stage.work.apart).2.2 b mem q
        (List.mem_append_left _ own)).symm.mono part
  obtain ⟨⟨b, mem, part⟩, contents⟩ := h.topParts rows
  refine fun r own => ⟨(away mem r own).mono_right part, ?_⟩
  rcases contents with none | ⟨q, mem', part'⟩
  · intro x _ hit
    rw [none] at hit
    exact absurd hit (Nat.not_lt_zero _)
  · exact (away mem' r own).mono_right part'

/-- The top element is in use. -/
theorem Between.topOwned (h : Between H S base start E mine k m s L)
    (rows : L.rows = front ++ [row]) :
    H.Owned m (nextPlace L.out front) 24 ∧ H.Owned m row.ptr row.bytes.length := by
  obtain ⟨⟨b, mem, part⟩, contents⟩ := h.topParts rows
  refine ⟨h.stage.work.owned (r := (nextPlace L.out front, 24))
    ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩, ?_⟩
  rcases contents with none | ⟨q, mem', part'⟩
  · intro i lt
    simp [none] at lt
  · exact h.stage.work.owned (r := (row.ptr, row.bytes.length))
      ⟨q, List.mem_cons_of_mem _ (List.mem_append_left _ mem'), part'⟩

/-- The growing insertion adds the top element of the main stack to the
alternative stack. -/
theorem Between.altGrow (fixed : EvalFixed p H lib S base start cell E) (exec : EvalExec S E)
    (h : Between H S base start E mine (k + 1 + units (24 * grown L.altRows.length)) u.mem s L)
    (rows : L.rows = front ++ [row])
    (call : Calling E.sp g m growEntry back u) (evenBack : back.toNat % 2 = 0)
    (dst : u.regs 10 = E.sp + 336#64) (pos : u.regs 11 = nextPlace L.altOut L.altRows)
    (src : u.regs 12 = nextPlace L.out front) (full : L.altRows.length = L.altCap)
    (few : L.altRows.length ≤ 4000000)
    (next : ∀ v array a, CallSite E.sp g back v →
      Between H S base start E mine k v.mem { s with altStack := row.bytes :: s.altStack }
        { L with altOut := array, altCap := grown L.altRows.length,
                 altRows := L.altRows ++ [⟨a, row.bytes.length, row.bytes⟩] } →
      Served p lib post v) : Served p lib post u := by
  have eq : E.sp - 112#64 + 112#64 = E.sp := BitVec.sub_add_cancel _ _
  have innerFrame : StackFrame S 4096 112 (E.sp - 112#64) :=
    fixed.frame.callee eq.symm (by decide) (by decide) (by decide)
  have fits : ∀ o ∈ growSlots ++ [((336#64 : Word), 24)],
      (o.1 + 65776#64).toNat + o.2 ≤ 67520 := by decide
  have ranges : growRanges (E.sp - 112#64) (E.sp + 336#64) L.altOut L.altCap =
      spots E.sp (growSlots ++ [(336#64, 24)]) ++ scriptBlocks L.altOut (24 * L.altCap) := by
    rw [growRanges, spots, List.map_append, ← spots, growSlots_spots]
    rfl
  have outer (b : Word × Nat) (mem : b ∈ scriptBlocks L.altOut (24 * L.altCap)) :
      b ∈ L.altBlocks := List.mem_append_left _ mem
  have inner := E.slots fits
  have clear := h.altItem rows (rs := growRanges (E.sp - 112#64) (E.sp + 336#64) L.altOut
    L.altCap) (by
      rw [ranges]
      intro r mem
      rcases List.mem_append.mp mem with mem | mem
      · exact .inl ((inner r mem).trans fixed.frame.inside)
      · exact .inr ⟨r, outer r mem, .refl⟩)
  have stage := h.stage
  rw [rows] at stage
  have fixed' := fixed.during (s := s) (L := L)
  obtain ⟨header, last, small, source, away, short⟩ := stage.top fixed'
  obtain ⟨contents, contentsAway⟩ := stage.topSpan fixed'
  have blocks : (L.blocks ++ (L.altBlocks ++ mine)).Perm (L.altBlocks ++ (L.blocks ++ mine)) :=
    List.perm_append_comm_assoc _ _ _
  have request : GrowCall p H S cell (E.sp - 112#64) g m back (E.sp + 336#64) L.altOut L.altCap
      L.altRows (nextPlace L.out front) row.ptr row.cap row.bytes u :=
    { call := eq.symm ▸ call
      even := evenBack
      dst := dst
      pos := pos
      src := src
      stack := h.alt
      full := full
      small := by omega
      outEven := h.altEven
      vecEven := by
        have := fixed.frame.aligned
        rw [BitVec.toNat_add, show (336#64 : Word).toNat = 336 from rfl]
        omega
      itemEven := place_even h.stage.even front
      inside := fixed.frame.slot 336#64 24 (by decide)
      apart := by
        have := spots_apart (sp := E.sp) (os := growSlots) (zs := [(336#64, 24)]) (by decide)
        rw [growSlots_spots] at this
        exact this _ (List.mem_singleton_self _) _ (by simp [spots])
      source := header
      short := short
      header := source
      contents := contents
      headerOwned := (h.topOwned rows).1
      contentsAway := contentsAway
      contentsOwned := (h.topOwned rows).2
      headerClear := fun r mem => (clear r mem).1
      contentsClear := fun r mem => (clear r mem).2 }
  refine growStack (mine := L.blocks ++ mine) fixed.ses fixed.linked fixed.third fixed.most
    fixed.span innerFrame request (h.stage.work.perm blocks)
    fun v array a site evenA trail work stack => next v array a (eq ▸ site) ?_
  obtain ⟨news, before, listed⟩ := h.trail
  have size : 24 * grown L.altRows.length ≠ 0 := by unfold grown; omega
  have keep := trail.keeps
  rw [ranges] at keep
  refine h.withAlt fixed exec keep (fun r mem => ?_) (by decide) fits stack evenA ?_ ?_
    (work.perm ?_) ⟨_, before.trans trail ?_, ?_⟩
  · exact (List.mem_append.mp mem).imp_right fun mem =>
      ⟨r, List.mem_append_left _ (outer r mem), .refl⟩
  · intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact h.altShort r mem
    · exact List.mem_singleton.mp mem ▸ short
  · rw [stackItems_snoc, h.altItems]
  · exact List.perm_append_comm_assoc _ _ _
  · rw [ranges]
    intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨E.range, by simp [EvalCall.ranges], inner r mem⟩
    · exact ⟨r, List.mem_append_right _ (listed r (List.mem_append_right _ (outer r mem))), .refl⟩
  · intro b mem
    simp only [stackBlocks, rowBlocks_snoc, blocks_some size, List.mem_append,
      List.mem_singleton] at mem ⊢
    rcases mem with mem | mem | mem | mem
    · exact .inr (listed b (List.mem_append_left _ mem))
    · exact .inl (.inr mem)
    · exact .inr (listed b (List.mem_append_right _ (List.mem_append_right _ mem)))
    · exact .inl (.inl mem)

end BtcLean.Impl.ISA.RV64.CoreEval
