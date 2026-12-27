import BtcLean.Impl.ISA.RV64.Chain.Active.ChainAt
import BtcLean.Impl.ISA.RV64.Chain.Since

/-!
  # A vector of pointers with room to grow in Core on RV64

  The active chain is a vector of the C++ library. It owns a block of the allocator that may be
  longer than the entries.

  Checked claims:
  * `EntryVector.chain`: the vector is the active chain in the sense of `ChainAt`.
  * `EntryVector.past`: the vector survives a step that keeps its bytes and its block.
  * `EntryVector.extended`: the vector with new null entries in the old block.
  * `EntryVector.set`, `EntryVector.cut`: the vector after a store to an entry, and after a store of
    an earlier end.
  * `entries_grown`: old entries followed by zeros are the entries of a longer vector.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {a b c : Word} {cap i k n : Nat} {xs : List Word}
  {S gone : List (Word × Nat)} {m heap : Memory}

/-- A step that keeps a block may also be described as one that returns it. -/
theorem Since.loose {ok : Word → Prop} {H : Heap ok}
    {gone S : List (Word × Nat)} {c : Nat} {m heap : Memory} (h : Since H [] (gone ++ S) c m heap) :
    Since H gone S c m heap :=
  ⟨h.keeps, fun x own _ => h.used x own (by simp [Outside]), fun a k pos nonzero live _ =>
    h.blocks a k pos nonzero live (by simp), h.room⟩

/-- A later step that returns no block. It may also change the ranges that count as returned. -/
theorem Since.again {ok : Word → Prop} {H : Heap ok} {gone S T : List (Word × Nat)} {c d : Nat}
    {m mid heap : Memory} (h : Since H gone S c m mid) (k : Since H [] T d mid heap)
    (inside : ∀ q ∈ T, (∃ r ∈ gone ++ S, Part q r) ∨ Unused H m q) :
    Since H gone S (c + d) m heap := by
  refine ⟨fun x own gap => ?_, fun x own gap => k.used x (h.used x own gap) (by simp [Outside]),
    fun a j pos nonzero live ne =>
      k.blocks a j pos nonzero (h.blocks a j pos nonzero live ne) (by simp), fun j all => ?_⟩
  · have first := h.keeps x own gap
    have second := k.keeps x first.2 (outside_iff.mpr fun q mem hit => ?_)
    · exact ⟨second.1.trans first.1, second.2⟩
    rcases inside q mem with ⟨r, mem, part⟩ | new
    · exact outside_iff.mp gap r mem (part x hit)
    · exact new x hit own
  · refine k.room j (h.room _ ?_)
    rwa [Nat.add_assoc, Nat.add_comm d]

/-- The program may use the start of a range. -/
theorem owned_front {read write : Word → Prop} {al : Nat} (h : Owned read write al (a, n))
    (le : k ≤ n) : Owned read write al (a, k) := by
  obtain ⟨⟨aligned, edge, shown⟩, _, own⟩ := h
  dsimp only at edge shown own
  exact ⟨⟨aligned, by dsimp only; omega, fun i lt => shown i (Nat.lt_of_lt_of_le lt le)⟩,
    by dsimp only; omega, fun i lt => own i (Nat.lt_of_lt_of_le lt le)⟩

/-- The words `xs` are in memory from the address `a` on. -/
def EntriesAt (a : Word) (xs : List Word) (m : Memory) : Prop :=
  ∀ i e, xs[i]? = some e → readLE m (a + BitVec.ofNat 64 (8 * i)) 8 = e

/-- The vector at the address `c` holds the entries `xs`. Its block starts at `a` and has room for
`cap` entries. -/
structure EntryVector (p : Permissions) (H : Heap (Data p)) (c a : Word) (cap : Nat)
    (xs : List Word) (m : Memory) : Prop where
  /-- The program may use the object. -/
  object : Owned p.readable p.writable 8 (c, 24)
  /-- The object is in use. -/
  taken : H.Owned m c 24
  /-- The start of the block. -/
  first : readLE m c 8 = a
  /-- The end of the entries. -/
  last : readLE m (c + 8#64) 8 = a + BitVec.ofNat 64 (8 * xs.length)
  /-- The end of the block. -/
  edge : readLE m (c + 16#64) 8 = a + BitVec.ofNat 64 (8 * cap)
  /-- The entries fit the block. -/
  fit : xs.length ≤ cap
  /-- The block is not too large. -/
  small : 8 * cap ≤ largeLimit
  /-- The program may use the block. -/
  own : Owned p.readable p.writable 8 (a, 8 * cap)
  /-- There is a block, or the pointers are null. -/
  live : cap = 0 ∧ a = 0#64 ∨ 0 < cap ∧ a ≠ 0#64 ∧ H.block m a (8 * cap)
  /-- The object is not in its block. -/
  gap : Apart (c, 24) (a, 8 * cap)
  /-- The entries. -/
  items : EntriesAt a xs m

/-- The entries of a copy, followed by zeros. -/
theorem entries_grown (items : EntriesAt a xs m) (copy : Copy m heap b a (8 * xs.length))
    (zeros : Zeros heap (b + BitVec.ofNat 64 (8 * xs.length)) (8 * n)) :
    EntriesAt b (xs ++ List.replicate n 0#64) heap := fun i e item => by
  by_cases low : i < xs.length
  · rw [List.getElem?_append_left low] at item
    exact (read_copied (copy_slice (o := 8 * i) (k := 8) copy (by omega))).trans (items i e item)
  · rw [List.getElem?_append_right (by omega), List.getElem?_replicate] at item
    split_ifs at item with lt
    obtain rfl := Option.some.inj item
    have zeros' : Zeros heap (b + BitVec.ofNat 64 (8 * i)) 8 := fun j less => by
      have := zeros (8 * (i - xs.length) + j) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add,
        show 8 * xs.length + (8 * (i - xs.length) + j) = 8 * i + j by omega, BitVec.ofNat_add,
        ← BitVec.add_assoc] at this
    exact read_zeros zeros' (BitVec.add_zero _).symm (BitVec.add_zero _).symm (by decide)

/-- The entries survive a step that keeps them. -/
theorem EntriesAt.copied (items : EntriesAt a xs m) (copy : Copy m heap a a (8 * xs.length)) :
    EntriesAt a xs heap := by
  have := entries_grown (n := 0) items copy fun _ lt => absurd lt (Nat.not_lt_zero _)
  rwa [List.replicate_zero, List.append_nil] at this

/-- The first entries. -/
theorem EntriesAt.take (items : EntriesAt a xs m) (n : Nat) : EntriesAt a (xs.take n) m :=
  fun i e item => items i e (by
    rw [List.getElem?_take] at item
    split_ifs at item
    exact item)

/-- The vector is the active chain. -/
theorem EntryVector.chain (h : EntryVector p H c a cap xs m) : ChainAt p c a xs m := by
  have shown := h.object.toShown
  have fit := h.fit
  have small := h.small
  unfold largeLimit at small
  exact ⟨by region, h.first, h.last, by omega, (owned_front h.own (by omega)).toShown, h.items⟩

/-- The block is in use. -/
theorem EntryVector.block (h : EntryVector p H c a cap xs m) : H.Owned m a (8 * cap) := by
  rcases h.live with ⟨rfl, _⟩ | ⟨_, _, live⟩
  · exact fun i lt => absurd lt (Nat.not_lt_zero i)
  · exact Heap.block_owned live

/-- The program may use the cell of an entry. -/
theorem EntryVector.cell (h : EntryVector p H c a cap xs m) (lt : i < cap) :
    Owned p.readable p.writable 8 (a + BitVec.ofNat 64 (8 * i), 8) := by
  refine ⟨⟨?_, h.own.read.field (8 * i) 8 (by omega)⟩, h.own.write.field (8 * i) 8 (by omega)⟩
  have := h.own.aligned
  dsimp only at this ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The vector survives a step that keeps its bytes. The step may return other blocks. -/
theorem EntryVector.past (h : EntryVector p H c a cap xs m) (step : Since H gone S k m heap)
    (one : ∀ q ∈ gone ++ S, Apart q (c, 24)) (two : ∀ q ∈ gone ++ S, Apart q (a, 8 * cap))
    (some : ∀ g ∈ gone, 0 < g.2) : EntryVector p H c a cap xs heap := by
  have object : Copy m heap c c 24 := keeps_copy step.keeps h.taken one
  have block : Copy m heap a a (8 * cap) := keeps_copy step.keeps h.block two
  obtain ⟨own, taken, first, last, edge, fit, small, array, live, gap, items⟩ := h
  refine ⟨own, fun i lt => step.used _ (taken i lt) fun q mem => ?_, by rv_fact, by rv_fact,
    by rv_fact, fit, small, array, live.imp id ?_, gap, items.copied (copy_head block (by omega))⟩
  · exact (one q (List.mem_append_left _ mem)).reads i lt
  · rintro ⟨pos, nonzero, live⟩
    refine ⟨pos, nonzero, step.blocks _ _ (by omega) nonzero live fun g mem eq => ?_⟩
    refine two g (List.mem_append_left _ mem) a ?_ ?_
    · rw [Hits, eq, BitVec.sub_self]
      exact some g mem
    · rw [Hits, BitVec.sub_self]
      exact Nat.mul_pos (by decide) pos

/-- The vector has `n` new entries, which are null, in the old block. -/
theorem EntryVector.extended {T : Word × Nat} (h : EntryVector p H c a cap xs m)
    (space : xs.length + n ≤ cap)
    (stores : Changes [(a + BitVec.ofNat 64 (8 * xs.length), 8 * n), (c + 8#64, 8), T] m heap)
    (one : Apart T (c, 24)) (two : Apart T (a, 8 * cap)) (used : H.Owned m T.1 T.2)
    (zeros : Zeros heap (a + BitVec.ofNat 64 (8 * xs.length)) (8 * n))
    (last' : readLE heap (c + 8#64) 8 = a + BitVec.ofNat 64 (8 * (xs.length + n))) :
    EntryVector p H c a cap (xs ++ List.replicate n 0#64) heap ∧
      Since H [] [(a, 8 * cap), (c, 24), T] 0 m heap := by
  have block := h.block
  obtain ⟨own, taken, first, last, edge, fit, small, array, live, gap, items⟩ := h
  have tail : Part (a + BitVec.ofNat 64 (8 * xs.length), 8 * n) (a, 8 * cap) :=
    part_slice (by omega)
  have field : Part (c + 8#64, 8) (c, 24) := by region
  have step : Since H [] [(a, 8 * cap), (c, 24), T] 0 m heap := by
    refine .changes (stores.parts ?_) ?_ <;>
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    · exact ⟨⟨_, .head _, tail⟩, ⟨_, .tail _ (.head _), field⟩, ⟨_, .tail _ (.tail _ (.head _)),
        .refl⟩⟩
    · exact ⟨block, taken, used⟩
  have old : Copy m heap a a (8 * xs.length) := changes_copy stores (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, (gap.mono field).mono_right (.head (by omega)), two.mono_right (.head (by omega))⟩
    have := slice_apart (a := a) (o := 0) (k := 8 * xs.length) (q := 8 * xs.length) (j := 8 * n)
      (by omega) (by unfold largeLimit at small; omega)
    rwa [BitVec.add_zero] at this)
  have away (o : Nat) (sep : o + 8 ≤ 8 ∨ 16 ≤ o) (fit : o + 8 ≤ 24) :
      Copy m heap (c + BitVec.ofNat 64 o) (c + BitVec.ofNat 64 o) 8 := changes_copy stores (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨(gap.symm.mono tail).mono_right (part_slice fit), ?_, one.mono_right (part_slice fit)⟩
    rcases sep with low | high
    · exact slice_apart (o := o) (k := 8) (q := 8) (j := 8) low (by decide)
    · exact (slice_apart (o := 8) (k := 8) (q := o) (j := 8) high (by omega)).symm)
  have first' := (read_copied (away 0 (.inl (by decide)) (by decide))).trans
    ((congrArg (readLE m · 8) (BitVec.add_zero c)).trans first)
  have edge' := (read_copied (away 16 (.inr (by decide)) (by decide))).trans edge
  rw [BitVec.add_zero] at first'
  refine ⟨⟨own, step.owned taken, first', ?_, edge', ?_, small, array, live.imp id ?_, gap,
    entries_grown items old zeros⟩, step⟩
  · rw [last', List.length_append, List.length_replicate]
  · rwa [List.length_append, List.length_replicate]
  · rintro ⟨pos, nonzero, live⟩
    exact ⟨pos, nonzero, step.blocks _ _ (by omega) nonzero live (by simp)⟩

/-- The vector after a store to one of its entries. -/
theorem EntryVector.set {e : Word} (h : EntryVector p H c a cap xs m) (lt : k < xs.length)
    (stores : Changes [(a + BitVec.ofNat 64 (8 * k), 8)] m heap)
    (value : readLE heap (a + BitVec.ofNat 64 (8 * k)) 8 = e) :
    EntryVector p H c a cap (xs.set k e) heap ∧ Since H [] [(a, 8 * cap)] 0 m heap := by
  have block := h.block
  obtain ⟨own, taken, first, last, edge, fit, small, array, live, gap, items⟩ := h
  have inside : Part (a + BitVec.ofNat 64 (8 * k), 8) (a, 8 * cap) := part_slice (by omega)
  have step : Since H [] [(a, 8 * cap)] 0 m heap :=
    .changes (stores.parts (List.forall_mem_singleton.mpr ⟨_, .head _, inside⟩))
      (List.forall_mem_singleton.mpr block)
  have object : Copy m heap c c 24 :=
    changes_copy stores (List.forall_mem_singleton.mpr (gap.symm.mono inside))
  refine ⟨⟨own, step.owned taken, by rv_fact, ?_, by rv_fact, ?_, small, array, live.imp id ?_, gap,
    fun i x item => ?_⟩, step⟩
  · rw [List.length_set]
    rv_fact
  · rwa [List.length_set]
  · rintro ⟨pos, nonzero, live⟩
    exact ⟨pos, nonzero, step.blocks _ _ (by omega) nonzero live (by simp)⟩
  · rw [List.getElem?_set] at item
    split_ifs at item with same
    · subst same
      exact value.trans (Option.some.inj item)
    · have inside' : i < xs.length := (List.getElem?_eq_some_iff.mp item).1
      refine (read_copied (changes_copy stores (List.forall_mem_singleton.mpr ?_))).trans
        (items i x item)
      unfold largeLimit at small
      rcases Nat.lt_or_gt_of_ne same with less | more
      · exact (slice_apart (by omega) (by omega)).symm
      · exact slice_apart (by omega) (by omega)

/-- The vector after a store of an earlier end. -/
theorem EntryVector.cut (h : EntryVector p H c a cap xs m) (le : k ≤ xs.length)
    (stores : Changes [(c + 8#64, 8)] m heap)
    (value : readLE heap (c + 8#64) 8 = a + BitVec.ofNat 64 (8 * k)) :
    EntryVector p H c a cap (xs.take k) heap ∧ Since H [] [(c, 24)] 0 m heap := by
  obtain ⟨own, taken, first, last, edge, fit, small, array, live, gap, items⟩ := h
  have field : Part (c + 8#64, 8) (c, 24) := by region
  have step : Since H [] [(c, 24)] 0 m heap :=
    .changes (stores.parts (List.forall_mem_singleton.mpr ⟨_, .head _, field⟩))
      (List.forall_mem_singleton.mpr taken)
  have front : Copy m heap c c 8 := changes_copy stores (List.forall_mem_singleton.mpr (by region))
  have back : Copy m heap (c + 16#64) (c + 16#64) 8 :=
    changes_copy stores (List.forall_mem_singleton.mpr (by region))
  have block : Copy m heap a a (8 * cap) :=
    changes_copy stores (List.forall_mem_singleton.mpr (gap.mono field))
  have size : (xs.take k).length = k := by rw [List.length_take, Nat.min_eq_left le]
  refine ⟨⟨own, step.owned taken, by rv_fact, by rw [size, value], by rv_fact, by omega, small,
    array, live.imp id ?_, gap, (items.take k).copied (copy_head block (by omega))⟩, step⟩
  rintro ⟨pos, nonzero, live⟩
  exact ⟨pos, nonzero, step.blocks _ _ (by omega) nonzero live (by simp)⟩

/-- Zeros in front of zeros. -/
theorem zeros_front (first : readLE m a 8 = 0#64) (rest : Zeros m (a + 8#64) (8 * n)) :
    Zeros m a (8 * (n + 1)) := fun i lt => by
  by_cases low : i < 8
  · have := readLE_byte m a (w := 8) (i := i) (by decide) low
    rw [first] at this
    exact this.symm.trans (by simp)
  · have := rest (i - 8) (by omega)
    rwa [BitVec.add_assoc, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
      Nat.add_sub_cancel' (by omega)] at this

end BtcLean.Impl.ISA.RV64.Chain
