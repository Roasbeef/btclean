import BtcLean.Impl.ISA.X86.Chain.Go.ListAt

/-!
  # Changing a list of Go's container/list on x86-64

  Each change of a list writes one link of a neighbour. The neighbour is the list
  object or the element at one end. The function owns this link in both cases, so
  it needs no case split. The ranges `rest` are the parts of the elements that
  stay as they are.

  Checked claims:
  * `ListAt.front`: `PushFront` adds an element at the front.
  * `ListAt.back`: `PushBack` adds an element at the back.
  * `ListAt.pop`: `Remove` takes away the element at the front.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Ring elements mem_elements ring_split)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages

variable {m : Memory} {l x v p : Word} {xs vs : List Word}

/-- The link behind the front. -/
private theorem front_slot (ring : Ring m p xs l) (away : Away (l, 48) (elements xs))
    (apart : (elements xs).Pairwise Apart) :
    ∃ rest : List (Word × Nat), Covered [(xs.headD l + 8#64, 8)] ((l, 48) :: elements xs) ∧
      (∀ t ∈ rest, ∃ e ∈ elements xs, Part t e) ∧
      Away (xs.headD l + 8#64, 8) ((l, 8) :: (l + 16#64, 32) :: rest) ∧
      (xs ≠ [] → Apart (xs.headD l + 8#64, 8) (l + 8#64, 8)) ∧
      ∀ (heap : Memory) (q : Word), (∀ t ∈ rest, Same t m heap) → readLE heap q 8 = xs.headD l →
        readLE heap (xs.headD l + 8#64) 8 = q →
        (xs ≠ [] → readLE heap (l + 8#64) 8 = readLE m (l + 8#64) 8) →
        Ring heap q xs l ∧ ∀ x ∈ xs, Same (x + 16#64, 24) m heap := by
  cases xs with
  | nil =>
    refine ⟨[], (by region : Covered [(l + 8#64, 8)] [(l, 48)]), fun _ mem => (nomatch mem),
      (by region : Away (l + 8#64, 8) [(l, 8), (l + 16#64, 32)]), fun no => absurd rfl no,
      fun heap q _ one two _ => ⟨⟨one, two⟩, fun _ mem => (nomatch mem)⟩⟩
  | cons y ys =>
    have far : Apart (l, 48) (y, 40) := away _ (.head _)
    obtain ⟨near, others⟩ := List.pairwise_cons.mp apart
    simp only [List.headD_cons]
    refine ⟨(y, 8) :: (y + 16#64, 24) :: elements ys, ?_, ?_, ?_, fun _ => by region, ?_⟩
    · intro s mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨(y, 40), .tail _ (.head _), by region⟩
    · refine List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩,
        List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩, fun t mem => ⟨t, .tail _ mem, .refl⟩⟩⟩
    · refine away_cons (by region) (away_cons (by region) (away_cons (by region)
        (away_cons (by region) fun t mem => ?_)))
      exact apart_parts (near t mem) (by region) .refl
    · intro heap q same one two back
      have first := same _ (.head _)
      have rest := same _ (.tail _ (.head _))
      have inner : ∀ x ∈ ys, Same (x, 40) m heap := fun x mem =>
        same _ (.tail _ (.tail _ (mem_elements mem)))
      refine ⟨⟨one, two, ring.2.2.same (first.read .refl) (fun x mem z hit => ?_)
        (back (List.cons_ne_nil _ _))⟩, List.forall_mem_cons.mpr ⟨rest, fun x mem z hit => ?_⟩⟩
      · have part : Part (x, 16) (x, 40) := by region
        exact inner x mem z (part z hit)
      · have part : Part (x + 16#64, 24) (x, 40) := by region
        exact inner x mem z (part z hit)

/-- `PushFront` adds the element at `x`. Its neighbour is the old first element,
or the list object. -/
theorem ListAt.front (h : ListAt m l xs vs) (new : Away (x, 40) ((l, 48) :: elements xs))
    (some : x ≠ 0#64) :
    ∃ rest : List (Word × Nat), Covered [(xs.headD l + 8#64, 8)] ((l, 48) :: elements xs) ∧
      (∀ t ∈ rest, ∃ e ∈ elements xs, Part t e) ∧
      Away (xs.headD l + 8#64, 8) ((l, 8) :: (l + 16#64, 32) :: rest) ∧
      (xs ≠ [] → Apart (xs.headD l + 8#64, 8) (l + 8#64, 8)) ∧
      ∀ (heap : Memory) (v : Word), (∀ t ∈ rest, Same t m heap) → readLE heap l 8 = x →
        readLE heap (xs.headD l + 8#64) 8 = x →
        readLE heap (l + 40#64) 8 = readLE m (l + 40#64) 8 + 1#64 →
        readLE heap x 8 = xs.headD l → readLE heap (x + 8#64) 8 = l → ElementAt heap l x v →
        (xs ≠ [] → readLE heap (l + 8#64) 8 = readLE m (l + 8#64) 8) →
        ListAt heap l (x :: xs) (v :: vs) := by
  obtain ⟨rest, slot, parts, far, other, ring⟩ := front_slot h.ring h.away h.apart
  refine ⟨rest, slot, parts, far, other, fun heap v same one two size next prev elem back => ?_⟩
  obtain ⟨links, values⟩ := ring heap x same next two back
  refine ⟨⟨one, prev, links⟩, ?_, .cons elem (values_same h.values values),
    List.forall_mem_cons.mpr ⟨some, h.some⟩, away_cons (new _ (.head _)).symm h.away,
    List.pairwise_cons.mpr ⟨fun t mem => new t (.tail _ mem), h.apart⟩⟩
  rw [size, h.size, List.length_cons, BitVec.ofNat_add]

/-- `Remove` takes away the element at the front. Its neighbour is the next
element, or the list object. -/
theorem ListAt.pop (h : ListAt m l (x :: xs) (v :: vs)) :
    ∃ rest : List (Word × Nat), Covered [(xs.headD l + 8#64, 8)] ((l, 48) :: elements xs) ∧
      (∀ t ∈ rest, ∃ e ∈ elements xs, Part t e) ∧
      Away (xs.headD l + 8#64, 8) ((l, 8) :: (l + 16#64, 32) :: rest) ∧
      (xs ≠ [] → Apart (xs.headD l + 8#64, 8) (l + 8#64, 8)) ∧
      ∀ heap : Memory, (∀ t ∈ rest, Same t m heap) → readLE heap l 8 = xs.headD l →
        readLE heap (xs.headD l + 8#64) 8 = l →
        readLE heap (l + 40#64) 8 = readLE m (l + 40#64) 8 - 1#64 →
        (xs ≠ [] → readLE heap (l + 8#64) 8 = readLE m (l + 8#64) 8) → ListAt heap l xs vs := by
  have away : Away (l, 48) (elements xs) := fun t mem => h.away t (.tail _ mem)
  have apart := (List.pairwise_cons.mp h.apart).2
  obtain ⟨rest, slot, parts, far, other, ring⟩ := front_slot h.ring.2.2 away apart
  refine ⟨rest, slot, parts, far, other, fun heap same one two size back => ?_⟩
  obtain ⟨links, values⟩ := ring heap l same one two back
  cases h.values with
  | cons _ old =>
    refine ⟨links, ?_, values_same old values, fun y mem => h.some y (.tail _ mem), away, apart⟩
    rw [size, h.size, List.length_cons, BitVec.ofNat_add, BitVec.add_sub_cancel]

/-- `PushBack` adds the element at `x`. Its neighbour is the old last element, or
the list object. -/
theorem ListAt.back (h : ListAt m l xs vs) (new : Away (x, 40) ((l, 48) :: elements xs))
    (some : x ≠ 0#64) :
    readLE m (xs.getLastD l) 8 = l ∧
    ∃ rest : List (Word × Nat), Covered [(xs.getLastD l, 8)] ((l, 48) :: elements xs) ∧
      (∀ t ∈ rest, ∃ e ∈ elements xs, Part t e) ∧
      Away (xs.getLastD l, 8) ((l + 8#64, 40) :: rest) ∧
      (xs ≠ [] → Apart (xs.getLastD l, 8) (l, 8)) ∧
      ∀ (heap : Memory) (v : Word), (∀ t ∈ rest, Same t m heap) →
        readLE heap (xs.getLastD l) 8 = x → readLE heap (l + 8#64) 8 = x →
        readLE heap (l + 40#64) 8 = readLE m (l + 40#64) 8 + 1#64 →
        readLE heap x 8 = l → readLE heap (x + 8#64) 8 = xs.getLastD l → ElementAt heap l x v →
        (xs ≠ [] → readLE heap l 8 = readLE m l 8) → ListAt heap l (xs ++ [x]) (vs ++ [v]) := by
  have grown {heap v} (size : readLE heap (l + 40#64) 8 = readLE m (l + 40#64) 8 + 1#64)
      (elem : ElementAt heap l x v) (values : ∀ x ∈ xs, Same (x + 16#64, 24) m heap)
      (ring : Ring heap l (xs ++ [x]) l) : ListAt heap l (xs ++ [x]) (vs ++ [v]) := by
    have more : elements (xs ++ [x]) = elements xs ++ [(x, 40)] := List.map_append
    refine ⟨ring, ?_, List.rel_append (values_same h.values values) (.cons elem .nil), ?_, ?_, ?_⟩
    · rw [size, h.size, List.length_append, BitVec.ofNat_add]
      rfl
    · exact List.forall_mem_append.mpr ⟨h.some, List.forall_mem_singleton.mpr some⟩
    · rw [more]
      exact List.forall_mem_append.mpr
        ⟨h.away, List.forall_mem_singleton.mpr (new _ (.head _)).symm⟩
    · rw [more]
      refine List.pairwise_append.mpr ⟨h.apart, List.pairwise_singleton _ _, fun t mem u one => ?_⟩
      obtain rfl := List.mem_singleton.mp one
      exact (new t (.tail _ mem)).symm
  obtain rfl | ⟨ys, y, rfl⟩ := xs.eq_nil_or_concat'
  · refine ⟨h.ring.1, [], (by region : Covered [(l, 8)] [(l, 48)]), fun _ mem => (nomatch mem),
      (by region : Away (l, 8) [(l + 8#64, 40)]), fun no => absurd rfl no,
      fun heap v _ one two size next prev elem _ => ?_⟩
    exact grown size elem (fun _ mem => (nomatch mem)) ⟨one, prev, next, two⟩
  · have more : elements (ys ++ [y]) = elements ys ++ [(y, 40)] := List.map_append
    rw [List.getLastD_concat]
    have far : Apart (l, 48) (y, 40) := h.away _ (mem_elements (by simp))
    have near : ∀ t ∈ elements ys, Apart t (y, 40) := fun t mem =>
      (List.pairwise_append.mp (more ▸ h.apart)).2.2 t mem _ (.head _)
    obtain ⟨before, last, back⟩ := ring_split.mp h.ring
    refine ⟨last, (y + 8#64, 32) :: elements ys, ?_, ?_, ?_, fun _ => by region,
      fun heap v same one two size next prev elem first => ?_⟩
    · intro s mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨(y, 40), .tail _ (mem_elements (by simp)), by region⟩
    · refine List.forall_mem_cons.mpr
        ⟨⟨(y, 40), mem_elements (by simp), by region⟩, fun t mem => ?_⟩
      exact ⟨t, more ▸ List.mem_append_left _ mem, .refl⟩
    · refine away_cons (by region) (away_cons (by region) fun t mem => ?_)
      exact apart_parts (near t mem).symm (by region) .refl
    · have rest := same _ (.head _)
      have inner : ∀ x ∈ ys, Same (x, 40) m heap := fun x mem =>
        same _ (.tail _ (mem_elements mem))
      refine grown size elem (List.forall_mem_append.mpr ⟨fun x mem z hit => ?_,
        List.forall_mem_singleton.mpr fun z hit => ?_⟩) (ring_split.mpr ⟨ring_split.mpr
          ⟨before.same (first (by simp)) (fun x mem z hit => ?_) (rest.read (by region)),
            one, prev⟩, next, two⟩)
      · have part : Part (x + 16#64, 24) (x, 40) := by region
        exact inner x mem z (part z hit)
      · have part : Part (y + 16#64, 24) (y + 8#64, 32) := by region
        exact rest z (part z hit)
      · have part : Part (x, 16) (x, 40) := by region
        exact inner x mem z (part z hit)

end BtcLean.Impl.ISA.X86.Go
