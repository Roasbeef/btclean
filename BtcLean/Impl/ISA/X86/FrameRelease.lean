import BtcLean.Impl.ISA.X86.FrameRows

/-!
  # Byte vectors that a routine releases on x86-64

  At its end a routine releases an array of byte vectors one by one and then
  the block of their headers.

  Checked claims:
  * The remaining vectors survive the release of the first one.
  * The caller's ranges keep their values during storage calls.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

/-- The vectors `rows` from `cur` on are left. The blocks `others` contain
their headers. -/
structure RowsLeft {p : Permissions} (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (A : FrameShape) (sp : Word) (rest mine : List (Word × Nat)) (k : Nat) (m : Memory)
    (vals : List (Word × Nat × Word)) (cur : Word) (rows : List StackRow)
    (others : List (Word × Nat)) : Prop where
  /-- The variables and the storage. -/
  state : FrameState H S base start A sp rest mine k m vals (rowBlocks rows ++ others)
  /-- The vectors. -/
  here : RowsAt m cur rows
  /-- Their headers are in one of the other blocks. -/
  inside : rows ≠ [] → ∃ b ∈ others, Part (cur, 24 * rows.length) b
  /-- There are not too many. -/
  few : rows.length ≤ 8000512

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs sp cur back pc : Word} {A : FrameShape}
  {rest mine others blocks rs os : List (Word × Nat)} {k : Nat} {g : Nat → Word}
  {vals news : List (Word × Nat × Word)} {rows : List StackRow} {row : StackRow}
  {r : Word × Nat} {u : State} {post : State → Prop}

/-- A range of the caller keeps its value while blocks and the frame
change. -/
theorem FrameState.caller (h : FrameState H S base start A sp rest mine k m vals blocks)
    (fixed : FrameFixed p H lib S base fs A sp rest) (keep : H.Keeps (rs ++ spots sp os) m heap)
    (own : ∀ q ∈ rs, q ∈ blocks) (fit : A.Fits os) (mem : r ∈ rest) :
    readLE heap r.1 r.2 = readLE m r.1 r.2 := by
  refine keep.read (h.work.owned ⟨S, List.mem_cons_self, fixed.inside r mem⟩)
    (Clear.apart (r := r) fun q mem' => ?_)
  rcases List.mem_append.mp mem' with mem' | mem'
  · exact (h.away (fixed.inside r mem) q (own q mem')).symm
  · exact (fixed.apart r mem).mono (A.slots fit q mem')

/-- The first vector is gone. -/
theorem RowsLeft.pop
    (h : RowsLeft H S base start A sp rest mine k m vals cur (row :: rows) others)
    (fixed : FrameFixed p H lib S base fs A sp rest) (keep : H.Keeps (rs ++ spots sp os) m heap)
    (own : ∀ r ∈ rs, r ∈ row.blocks) (fit : A.Fits os)
    (state : FrameState H S base start A sp rest mine k heap news (rowBlocks rows ++ others)) :
    RowsLeft H S base start A sp rest mine k heap news (cur + 24#64) rows others := by
  have few := h.few
  rw [List.length_cons] at few
  have place (i : Nat) : cur + 24#64 + word (24 * i) = cur + word (24 * (i + 1)) := by
    rw [BitVec.add_assoc, show (24#64 : Word) = word 24 from rfl, Counts.add, Nat.mul_add_one,
      Nat.add_comm]
  have tail : RowsAt m (cur + 24#64) rows := by
    intro i lt
    rw [place]
    exact h.here (i + 1) (by simpa using lt)
  obtain ⟨b, mem, part⟩ := h.inside (List.cons_ne_nil _ _)
  have inside : Part (cur + 24#64, 24 * rows.length) b := by
    refine Part.trans (Part.at_ (s := (cur, 24 * (row :: rows).length)) 24#64 _ ?_) part
    rw [List.length_cons]
    change 24 + _ ≤ _
    omega
  have split : rowBlocks (row :: rows) ++ others = row.blocks ++ (rowBlocks rows ++ others) := by
    simp [rowBlocks]
  have pairs := (List.pairwise_append.mp h.state.work.apart).1
  rw [split] at pairs
  have apart := (List.pairwise_append.mp pairs).2.2
  have sub (c : Word × Nat) (mem : c ∈ rowBlocks rows ++ others) :
      c ∈ rowBlocks (row :: rows) ++ others := split ▸ List.mem_append_right _ mem
  exact ⟨state, h.state.vectors fixed keep fit tail inside (by omega)
    (fun _ => sub b (List.mem_append_right _ mem))
    (fun c mem => sub c (List.mem_append_left _ mem)) fun r mem' =>
      ⟨fun _ => (apart r (own r mem') b (List.mem_append_right _ mem)).mono_right inside,
        fun c mem => apart r (own r mem') c (List.mem_append_left _ mem)⟩,
    fun _ => ⟨b, mem, inside⟩, by omega⟩

/-- The first vector releases its block. -/
theorem RowsLeft.free
    (h : RowsLeft H S base start A sp rest mine k m vals cur (row :: rows) others)
    (fixed : FrameFixed p H lib S base fs A sp rest) (above : Clearance A vals)
    (some : row.cap ≠ 0) (small : row.cap ≤ 4000000)
    (call : Calling sp fs g m (HeapService.delete).base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (block : u.regs 7 = row.ptr) (count : u.regs 6 = word row.cap)
    (next : ∀ v, CallSite sp fs g back v →
      (∀ r ∈ rest, readLE v.mem r.1 r.2 = readLE m r.1 r.2) →
      RowsLeft H S base start A sp rest mine k v.mem vals (cur + 24#64) rows others →
      Served p lib post v) : Served p lib post u := by
  have s1 := h.state.call fixed above call
  have own : row.blocks = [(row.ptr, row.cap)] := blocks_some some
  have split : rowBlocks (row :: rows) ++ others =
      (row.ptr, row.cap) :: (rowBlocks rows ++ others) := by
    change row.blocks ++ rowBlocks rows ++ others = _
    rw [own]
    rfl
  have linkKeep : H.Keeps ([] ++ spots sp [(18446744073709551608#64, 8)]) m u.mem :=
    h.state.own (rs := []) fixed (callChanges call) (by simp) fixed.link
  have h1 : RowsLeft H S base start A sp rest mine k u.mem vals cur (row :: rows) others := by
    have few := h.few
    obtain ⟨b, mem, part⟩ := h.inside (List.cons_ne_nil _ _)
    exact ⟨s1, h.state.vectors (rs := []) fixed linkKeep fixed.link h.here part (by omega)
      (fun _ => List.mem_append_right _ mem) (fun c mem => List.mem_append_left _ mem) (by simp),
      h.inside, few⟩
  rw [split] at s1
  refine s1.destroy fixed above call df user block count (by omega) fun v site keep state => ?_
  refine next v site (fun r mem => ?_) (h1.pop (rs := [(row.ptr, row.cap)]) (os := callSlots)
    fixed keep (by simp [own]) fixed.calls state)
  exact (s1.caller (rs := [(row.ptr, row.cap)]) (os := callSlots) fixed keep (by simp)
    fixed.calls mem).trans (h.state.caller (rs := []) fixed linkKeep (by simp) fixed.link mem)

end BtcLean.Impl.ISA.X86
