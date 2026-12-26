import BtcLean.Impl.ISA.Core.StackRows
import BtcLean.Impl.ISA.X86.ScriptHashState

/-!
  # The state of VerifyScript during the release on x86-64

  Two arrays of elements are left at the end, the copy and the stack. The
  first one is released while the other one waits.

  Checked claims:
  * Releasing an element or an outer block keeps all remaining elements.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

/-- The blocks of both arrays. -/
def releaseBlocks (one : Word × Nat) (rest : List StackRow) (two : Word × Nat)
    (others : List StackRow) : List (Word × Nat) :=
  rowBlocks rest ++ (scriptBlocks one.1 one.2 ++ (scriptBlocks two.1 two.2 ++ rowBlocks others))

/-- The elements `rest` from `cur` on are left in the block `one`. The
elements `others` wait in the block `two`. -/
structure ReleaseState {p : Permissions} (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (R : VerifyCall) (mine : List (Word × Nat)) (k : Nat) (m : Memory)
    (vals : List (Word × Nat × Word)) (one : Word × Nat) (cur : Word) (rest : List StackRow)
    (two : Word × Nat) (others : List StackRow) (code : Word) : Prop where
  /-- The variables and the storage. -/
  state : VerifyState H S base start R mine k m vals (releaseBlocks one rest two others)
  /-- The elements of the first array. -/
  here : RowsAt m cur rest
  /-- Their headers are in its block. -/
  inside : Part (cur, 24 * rest.length) one
  /-- They fit. -/
  room : 24 * rest.length ≤ one.2
  /-- The elements of the second array. -/
  there : RowsAt m two.1 others
  /-- They fit in its block. -/
  fit : 24 * others.length ≤ two.2
  /-- The first block is not larger than one request. -/
  small : one.2 ≤ 2 ^ 28
  /-- Neither is the second. -/
  small' : two.2 ≤ 2 ^ 28
  /-- Without a block the pointer is null. -/
  null : one.2 = 0 ↔ one.1 = 0
  /-- The same for the second array. -/
  null' : two.2 = 0 ↔ two.1 = 0
  /-- The status word. -/
  status : readLE m R.err 4 = code

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs cur back code : Word} {R : VerifyCall}
  {mine blocks rs os : List (Word × Nat)} {k size : Nat} {rows rest others : List StackRow}
  {row : StackRow} {one two outer : Word × Nat} {vals news : List (Word × Nat × Word)}
  {g : Nat → Word} {u : State} {post : State → Prop}

/-- Elements survive steps in the frame and in blocks apart from theirs. -/
theorem VerifyState.elements (h : VerifyState H S base start R mine k m vals blocks)
    (fixed : VerifyFixed p H lib S base start fs R)
    (keep : H.Keeps (rs ++ spots R.sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + 68560#64).toNat + o.2 ≤ 69328) (here : RowsAt m cur rows)
    (part : Part (cur, 24 * rows.length) outer) (small : 24 * rows.length < 2 ^ 64)
    (own : rows ≠ [] → outer ∈ blocks) (own' : ∀ b ∈ rowBlocks rows, b ∈ blocks)
    (gap : ∀ r ∈ rs, (rows ≠ [] → Apart r outer) ∧ ∀ b ∈ rowBlocks rows, Apart r b) :
    RowsAt heap cur rows := by
  by_cases none : rows = []
  · subst none
    exact fun i lt => absurd lt (Nat.not_lt_zero _)
  have stacked (r : Word × Nat) (mem : r ∈ spots R.sp os) : Part r S :=
    (R.slots fit r mem).trans fixed.frame.inside
  refine here.keeps keep (size := 24 * rows.length) le_rfl small
    (h.work.owned (r := (cur, 24 * rows.length)) ⟨outer, List.mem_cons_of_mem _
      (List.mem_append_left _ (own none)), part⟩) (fun r mem => ?_)
    (fun b mem => h.owned (own' b mem)) fun r mem b mem' => ?_
  · rcases List.mem_append.mp mem with mem | mem
    · exact ((gap r mem).1 none).mono_right part
    · exact (h.away (stacked r mem) _ (own none)).mono_right part
  · rcases List.mem_append.mp mem with mem | mem
    · exact (gap r mem).2 b mem'
    · exact h.away (stacked r mem) b (own' b mem')

/-- The status word survives the same steps. -/
theorem VerifyState.status (h : VerifyState H S base start R mine k m vals blocks)
    (fixed : VerifyFixed p H lib S base start fs R)
    (keep : H.Keeps (rs ++ spots R.sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + 68560#64).toNat + o.2 ≤ 69328) (own : ∀ r ∈ rs, r ∈ blocks) :
    readLE heap R.err 4 = readLE m R.err 4 := by
  refine keep.read (h.work.owned (r := (R.err, 4)) ⟨S, List.mem_cons_self, fixed.errInside⟩)
    (Clear.apart (r := (R.err, 4)) fun r mem => ?_)
  rcases List.mem_append.mp mem with mem | mem
  · exact (h.away fixed.errInside r (own r mem)).symm
  · exact fixed.errApart.mono (R.slots fit r mem)

/-- An outer block with elements is listed. -/
private theorem listed (some : rows ≠ []) (fit : 24 * rows.length ≤ outer.2) :
    outer ∈ scriptBlocks outer.1 outer.2 := by
  have := List.length_pos_iff.mpr some
  rw [blocks_some (by omega)]
  exact List.mem_singleton_self _

/-- Steps in the frame keep both arrays. -/
theorem ReleaseState.frame
    (h : ReleaseState H S base start R mine k m vals one cur rest two others code)
    (fixed : VerifyFixed p H lib S base start fs R) (keep : H.Keeps (spots R.sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + 68560#64).toNat + o.2 ≤ 69328)
    (state : VerifyState H S base start R mine k heap news (releaseBlocks one rest two others)) :
    ReleaseState H S base start R mine k heap news one cur rest two others code := by
  have := h.room
  have := h.fit
  have := h.small
  have := h.small'
  refine { h with
    state := state
    status := (h.state.status (rs := []) fixed keep fit (by simp)).trans h.status
    here := h.state.elements (rs := []) fixed keep fit h.here h.inside (by omega)
      (fun some => ?_) (fun b mem => ?_) (by simp)
    there := h.state.elements (rs := []) fixed keep fit h.there (.head h.fit) (by omega)
      (fun some => ?_) (fun b mem => ?_) (by simp) }
  · exact List.mem_append_right _ (List.mem_append_left _ (listed some h.room))
  · exact List.mem_append_left _ mem
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (listed some h.fit)))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ mem))

/-- The first element is gone. -/
theorem ReleaseState.pop
    (h : ReleaseState H S base start R mine k m vals one cur (row :: rest) two others code)
    (fixed : VerifyFixed p H lib S base start fs R)
    (keep : H.Keeps (rs ++ spots R.sp os) m heap) (own : ∀ r ∈ rs, r ∈ row.blocks)
    (fit : ∀ o ∈ os, (o.1 + 68560#64).toNat + o.2 ≤ 69328)
    (state : VerifyState H S base start R mine k heap news (releaseBlocks one rest two others)) :
    ReleaseState H S base start R mine k heap news one (cur + 24#64) rest two others code := by
  have room := h.room
  rw [List.length_cons] at room
  have := h.fit
  have := h.small
  have := h.small'
  have place (i : Nat) : cur + 24#64 + word (24 * i) = cur + word (24 * (i + 1)) := by
    rw [BitVec.add_assoc, show (24#64 : Word) = word 24 from rfl, Counts.add, Nat.mul_add_one,
      Nat.add_comm]
  have tail : RowsAt m (cur + 24#64) rest := by
    intro i lt
    rw [place]
    exact h.here (i + 1) (by simpa using lt)
  have inside : Part (cur + 24#64, 24 * rest.length) one := by
    refine Part.trans (Part.at_ (s := (cur, 24 * (row :: rest).length)) 24#64 _ ?_) h.inside
    rw [List.length_cons]
    change 24 + _ ≤ _
    omega
  have pairs := (List.pairwise_append.mp h.state.work.apart).1
  have split : releaseBlocks one (row :: rest) two others =
      row.blocks ++ releaseBlocks one rest two others := by
    simp [releaseBlocks, rowBlocks]
  rw [split] at pairs
  have apart := (List.pairwise_append.mp pairs).2.2
  have sub (b : Word × Nat) (mem : b ∈ releaseBlocks one rest two others) :
      b ∈ releaseBlocks one (row :: rest) two others := split ▸ List.mem_append_right _ mem
  have m1 (some : rest ≠ []) : one ∈ releaseBlocks one rest two others :=
    List.mem_append_right _ (List.mem_append_left _ (listed some (by omega)))
  have m2 (b : Word × Nat) (mem : b ∈ rowBlocks rest) : b ∈ releaseBlocks one rest two others :=
    List.mem_append_left _ mem
  have m3 (some : others ≠ []) : two ∈ releaseBlocks one rest two others :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (listed some h.fit)))
  have m4 (b : Word × Nat) (mem : b ∈ rowBlocks others) :
      b ∈ releaseBlocks one rest two others :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ mem))
  exact { h with
    state := state
    status := (h.state.status fixed keep fit fun r mem =>
      split ▸ List.mem_append_left _ (own r mem)).trans h.status
    inside := inside
    room := by omega
    here := h.state.elements fixed keep fit tail inside (by omega) (fun some => sub _ (m1 some))
      (fun b mem => sub b (m2 b mem)) fun r mem => ⟨fun some => apart r (own r mem) _ (m1 some),
        fun b mem' => apart r (own r mem) b (m2 b mem')⟩
    there := h.state.elements fixed keep fit h.there (.head h.fit) (by omega)
      (fun some => sub _ (m3 some)) (fun b mem => sub b (m4 b mem)) fun r mem =>
        ⟨fun some => apart r (own r mem) _ (m3 some),
          fun b mem' => apart r (own r mem) b (m4 b mem')⟩ }

/-- After the first outer block the second array comes next. -/
theorem ReleaseState.turn
    (h : ReleaseState H S base start R mine k m vals one cur [] two others code)
    (fixed : VerifyFixed p H lib S base start fs R)
    (keep : H.Keeps (rs ++ spots R.sp os) m heap)
    (own : ∀ r ∈ rs, r ∈ scriptBlocks one.1 one.2)
    (fit : ∀ o ∈ os, (o.1 + 68560#64).toNat + o.2 ≤ 69328)
    (state : VerifyState H S base start R mine k heap news
      (scriptBlocks two.1 two.2 ++ rowBlocks others)) :
    ReleaseState H S base start R mine k heap news two two.1 others (0, 0) [] code := by
  have := h.fit
  have := h.small'
  have pairs := (List.pairwise_append.mp h.state.work.apart).1
  change List.Pairwise Apart (scriptBlocks one.1 one.2 ++ _) at pairs
  have apart := (List.pairwise_append.mp pairs).2.2
  have sub (b : Word × Nat) (mem : b ∈ scriptBlocks two.1 two.2 ++ rowBlocks others) :
      b ∈ releaseBlocks one [] two others := List.mem_append_right _ (List.mem_append_right _ mem)
  have m3 (some : others ≠ []) : two ∈ scriptBlocks two.1 two.2 ++ rowBlocks others :=
    List.mem_append_left _ (listed some h.fit)
  refine ⟨state.perm ?_, h.state.elements fixed keep fit h.there (.head h.fit) (by omega)
    (fun some => sub _ (m3 some)) (fun b mem => sub b (List.mem_append_right _ mem)) fun r mem =>
      ⟨fun some => apart r (own r mem) _ (m3 some), fun b mem' =>
        apart r (own r mem) b (List.mem_append_right _ mem')⟩, .head h.fit, h.fit,
    fun i lt => absurd lt (Nat.not_lt_zero _), le_rfl, h.small', by decide, h.null', by simp,
    (h.state.status fixed keep fit fun r mem =>
      List.mem_append_right _ (List.mem_append_left _ (own r mem))).trans h.status⟩
  simpa [releaseBlocks, rowBlocks, scriptBlocks] using List.perm_append_comm

end BtcLean.Impl.ISA.X86.ScriptHash
