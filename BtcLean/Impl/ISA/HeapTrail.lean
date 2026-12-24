import BtcLean.Impl.ISA.HeapWork

/-!
  # What one step of a routine leaves alone

  A caller wants to know which of its own bytes a call may change. The
  call may also use blocks that did not exist before. Changes to those
  are invisible to the caller, so the bound does not list them.

  Checked claims:
  * Changes inside the listed ranges or the new blocks stay within the
    bound.
  * So do requests, resizing and releases of such blocks.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Since the memory `m` only bytes in `rs` and in the blocks `news` have
changed. Every address of a new block was free at that time or lies in
`rs`. -/
structure HeapTrail {ok : Word → Prop} (H : Heap ok) (rs : List (Word × Nat)) (m heap : Memory)
    (news : List (Word × Nat)) : Prop where
  /-- The bound on the changes. -/
  keeps : H.Keeps rs m heap
  /-- The new blocks. -/
  fresh : ∀ b ∈ news, ∀ x, Hits b x → H.taken m x → ∃ r ∈ rs, Hits r x

variable {ok : Word → Prop} {H : Heap ok} {rs qs news : List (Word × Nat)} {m heap out : Memory}
  {a b : Word} {n j : Nat}

/-- Nothing has happened yet. -/
theorem HeapTrail.start : HeapTrail H rs m m [] := ⟨.refl, by simp⟩

/-- An address in use at the start is outside every allowed change. -/
private theorem HeapTrail.outside (h : HeapTrail H rs m heap news)
    (inside : ∀ q ∈ qs, ∃ r ∈ rs ++ news, Part q r) {x : Word} (own : H.taken m x)
    (gap : Outside rs x) : Outside qs x := by
  refine outside_iff.mpr fun q mem hit => ?_
  obtain ⟨r, mem', part⟩ := inside q mem
  rcases List.mem_append.mp mem' with mem' | mem'
  · exact outside_iff.mp gap r mem' (part x hit)
  · obtain ⟨r, mem', hit⟩ := h.fresh r mem' x (part x hit) own
    exact outside_iff.mp gap r mem' hit

/-- A further step with allowed changes. -/
theorem HeapTrail.next (h : HeapTrail H rs m heap news) (k : H.Keeps qs heap out)
    (inside : ∀ q ∈ qs, ∃ r ∈ rs ++ news, Part q r) : HeapTrail H rs m out news := by
  refine ⟨fun x own gap => ?_, h.fresh⟩
  have first := h.keeps x own gap
  have second := k x first.2 (h.outside inside own gap)
  exact ⟨second.1.trans first.1, second.2⟩

/-- Stores to allowed ranges that the program owns. -/
theorem HeapTrail.changes (h : HeapTrail H rs m heap news) (k : Changes qs heap out)
    (own : ∀ q ∈ qs, H.Owned heap q.1 q.2) (inside : ∀ q ∈ qs, ∃ r ∈ rs ++ news, Part q r) :
    HeapTrail H rs m out news :=
  h.next (.changes k own) inside

/-- A request adds a new block. -/
theorem HeapTrail.grant (h : HeapTrail H rs m heap news) (g : H.Grant qs heap out n a)
    (inside : ∀ q ∈ qs, ∃ r ∈ rs, Part q r) : HeapTrail H rs m out ((a, n) :: news) := by
  refine ⟨(h.next g.keeps fun q mem => ?_).keeps, List.forall_mem_cons.mpr ⟨?_, h.fresh⟩⟩
  · obtain ⟨r, mem', part⟩ := inside q mem
    exact ⟨r, List.mem_append_left _ mem', part⟩
  · intro x hit own
    by_contra none
    obtain ⟨i, lt, rfl⟩ := hit.offset
    refine g.fresh i lt (h.keeps _ own (outside_iff.mpr fun r mem hit => none ⟨r, mem, hit⟩)).2

/-- Resizing an allowed block gives a new block. -/
theorem HeapTrail.regrant (h : HeapTrail H rs m heap news) (g : H.Regrant qs heap out b j n a)
    (inside : ∀ q ∈ qs, ∃ r ∈ rs, Part q r) (old : ∃ r ∈ rs ++ news, Part (b, j) r) :
    HeapTrail H rs m out ((a, n) :: news) := by
  refine ⟨(h.next g.keeps (List.forall_mem_cons.mpr ⟨old, fun q mem => ?_⟩)).keeps,
    List.forall_mem_cons.mpr ⟨?_, h.fresh⟩⟩
  · obtain ⟨r, mem', part⟩ := inside q mem
    exact ⟨r, List.mem_append_left _ mem', part⟩
  · intro x hit own
    by_contra none
    have gap : Outside rs x := outside_iff.mpr fun r mem hit => none ⟨r, mem, hit⟩
    have now := (h.keeps x own gap).2
    obtain ⟨i, lt, rfl⟩ := hit.offset
    have before : Hits (b, j) (a + word i) := g.fresh i lt now
    obtain ⟨r, mem, part⟩ := old
    rcases List.mem_append.mp mem with mem | mem
    · exact none ⟨r, mem, part _ before⟩
    · exact none (h.fresh r mem _ (part _ before) own)

/-- Releasing an allowed block. -/
theorem HeapTrail.release (h : HeapTrail H rs m heap news) (g : H.Release qs heap out b j)
    (inside : ∀ q ∈ qs, ∃ r ∈ rs, Part q r) (old : ∃ r ∈ rs ++ news, Part (b, j) r) :
    HeapTrail H rs m out news :=
  h.next g.keeps (List.forall_mem_cons.mpr ⟨old, fun q mem =>
    have ⟨r, mem', part⟩ := inside q mem
    ⟨r, List.mem_append_left _ mem', part⟩⟩)

/-- The bound of a call combines with what happened before. -/
theorem HeapTrail.trans {more : List (Word × Nat)} (h : HeapTrail H rs m heap news)
    (k : HeapTrail H qs heap out more) (inside : ∀ q ∈ qs, ∃ r ∈ rs ++ news, Part q r) :
    HeapTrail H rs m out (more ++ news) := by
  refine ⟨(h.next k.keeps inside).keeps, fun b mem x hit own => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · by_contra none
    have gap : Outside rs x := outside_iff.mpr fun r mem hit => none ⟨r, mem, hit⟩
    obtain ⟨q, mem', hit'⟩ := k.fresh b mem x hit (h.keeps x own gap).2
    exact outside_iff.mp (h.outside inside own gap) q mem' hit'
  · exact h.fresh b mem x hit own

/-- A listed range may also be named as a new block. -/
theorem HeapTrail.listed {more : List (Word × Nat)} (h : HeapTrail H rs m heap news)
    (own : ∀ b ∈ more, b ∈ rs) : HeapTrail H rs m heap (more ++ news) :=
  ⟨h.keeps, fun b mem x hit taken => (List.mem_append.mp mem).elim
    (fun mem => ⟨b, own b mem, hit⟩) fun mem => h.fresh b mem x hit taken⟩

/-- Old bounds may name larger ranges. -/
theorem HeapTrail.parts (h : HeapTrail H qs m heap news)
    (inside : ∀ q ∈ qs, ∃ r ∈ rs, Part q r) : HeapTrail H rs m heap news :=
  ⟨h.keeps.parts inside, fun b mem x hit own =>
    have ⟨q, mem', hit'⟩ := h.fresh b mem x hit own
    have ⟨r, mem, part⟩ := inside q mem'
    ⟨r, mem, part x hit'⟩⟩

end BtcLean.Impl.ISA
