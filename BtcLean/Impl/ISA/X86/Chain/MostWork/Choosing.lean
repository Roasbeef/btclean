import BtcLean.Impl.ISA.RV64.Chain.MostWork.Selecting

/-!
  # The memory during the choice of the best chain

  Checked claims:
  * `Choosing.quiet`, `Choosing.blamed`, `Choosing.erased`, `Choosing.noted`: the state survives
    the steps of the program.
  * `Choosing.left`: the allocator has room for a node for each entry without a mark.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Anew ChainPlace ChainView Dropped Narrowed SelectionAt Shape
  Since TipErased Unused Usable apart_ne movingParts node_part setParts tipBlocks unmarked
  unmarked_mark used_part)
open BtcLean.Impl.ISA.RV64.CoreSpend (Data)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic

/-- The memory was `m` at the start, with the state `V`. Now it has the state `V'`, and the
program has requested at most `c` blocks. The function uses the stack `S`. -/
structure Choosing (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (K : ChainPlace)
    (V : ChainView) (m : Memory) (V' : ChainView) (c : Nat) (heap : Memory) : Prop where
  /-- The read-only bytes are the same. -/
  same : Frozen p m heap
  /-- The state in memory. -/
  here : SelectionAt p H S K V' heap
  /-- What the program did to the candidates. -/
  narrowed : Narrowed K V V'
  /-- What it did to the memory. -/
  trail : Since H (tipBlocks V) (movingParts S K V) c m heap
  /-- The nodes of the set of changed entries are from the start, or they are new. -/
  anew : ∀ y ∈ V'.changed.list, y ∈ V.changed.list ∨ Anew H (tipBlocks V) m (y, 40)
  /-- Each request belongs to a new mark. -/
  cost : c + unmarked K V' = unmarked K V
  /-- The node has the blocks. -/
  stored : ∀ e ∈ K.known, V'.status e &&& 8#64 ≠ 0#64

variable {p : Permissions} {H : Heap (Data p)} {S Q : Word × Nat} {e k : Word} {K : ChainPlace}
  {V V' : ChainView} {m mid heap : Memory} {W : List (Word × Nat)} {c d : Nat}

/-- The allocator has room for a node for each entry without a mark. -/
theorem Choosing.left (h : Choosing p H S K V m V' c heap)
    (room : ∃ k, H.room m (k + unmarked K V)) : ∃ k, H.room heap (k + unmarked K V') := by
  obtain ⟨k, room⟩ := room
  exact ⟨k, h.trail.room _ (by rwa [Nat.add_assoc, Nat.add_comm _ c, h.cost])⟩

/-- A step that changes ranges that may change continues the run. -/
theorem Choosing.further {gone : List (Word × Nat)} (h : Choosing p H S K V m V' c mid)
    (step : Since H gone W d mid heap) (lost : ∀ q ∈ gone, ∃ x ∈ V'.tips.list, q = (x, 40))
    (inside : ∀ q ∈ W, ∃ s ∈ movingParts S K V', Part q s) :
    Since H (tipBlocks V) (movingParts S K V) (c + d) m heap := by
  refine (h.trail.join (Q := movingParts S K V') (step.parts inside)
    (fun q mem => ?_) fun q mem => ?_)
  · obtain ⟨x, node, rfl⟩ := lost q mem
    exact List.mem_map_of_mem (f := (·, 40)) (h.narrowed.fewer.mem node)
  · simp only [movingParts, List.mem_cons, List.mem_append, setParts, List.mem_map] at mem ⊢
    rcases mem with rfl | rfl | (rfl | ⟨x, mem, rfl⟩) | (rfl | ⟨x, mem, rfl⟩) | ⟨x, mem, rfl⟩
    · exact .inl ⟨_, .inl rfl, .refl⟩
    · exact .inl ⟨_, .inr (.inl rfl), .refl⟩
    · exact .inl ⟨_, .inr (.inr (.inl (.inl rfl))), .refl⟩
    · exact .inl ⟨_, .inr (.inr (.inl (.inr ⟨x, h.narrowed.fewer.mem mem, rfl⟩))), .refl⟩
    · exact .inl ⟨_, .inr (.inr (.inr (.inl (.inl rfl)))), .refl⟩
    · rcases h.anew x mem with old | new
      · exact .inl ⟨_, .inr (.inr (.inr (.inl (.inr ⟨x, old, rfl⟩)))), .refl⟩
      · exact .inr new
    · exact .inl ⟨_, .inr (.inr (.inr (.inr ⟨x, mem, rfl⟩))), .refl⟩

/-- A step that uses only the stack changes nothing. -/
theorem Choosing.quiet (h : Choosing p H S K V m V' c mid) (step : Changes [Q] mid heap)
    (part : Part Q S) (same : Frozen p mid heap) : Choosing p H S K V m V' c heap := by
  have since : Since H [] [Q] 0 mid heap := .changes step
    (List.forall_mem_singleton.mpr (used_part (h.here.used S (.head _)) part))
  exact { h with
    same := h.same.trans same
    here := h.here.quiet since (List.forall_mem_singleton.mpr part)
    trail := h.further since (by simp) (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩) }

/-- The program reports a failed entry. -/
theorem Choosing.blamed (h : Choosing p H S K V m V' c mid)
    (stores : Changes [(K.chainman + 24#64, 8)] mid heap) (same : Frozen p mid heap)
    (value : readLE heap (K.chainman + 24#64) 8 = e) (mem : e ∈ K.known)
    (bad : ¬Usable K.tree V.active V.status e) :
    Choosing p H S K V m { V' with worst := e } c heap := by
  obtain ⟨here, since⟩ := h.here.blamed stores value mem
  exact { h with
    same := h.same.trans same
    here := here
    narrowed := h.narrowed.blamed mem bad
    trail := h.further since (by simp) (List.forall_mem_singleton.mpr
      ⟨_, .tail _ (.head _), .refl⟩) }

/-- The program removes a candidate that the node cannot follow. The function that it calls uses
the stack `Q`. The rest of the stack stays as it is. -/
theorem Choosing.erased (h : Choosing p H S K V m V' c mid) (low : Part Q S)
    (same : Frozen p mid heap)
    (fewer : TipErased p H (K.state + 160#64) V'.tips V'.key k
      (Q :: setParts (K.state + 160#64) V'.tips.list) mid heap)
    (bad : ¬Usable K.tree V.active V.status k) :
    ∃ T gone, Dropped V'.tips V'.key k T gone ∧
      Choosing p H S K V m { V' with tips := T } c heap ∧
        ∀ b : Word × Nat, Part b S → Apart Q b → Copy mid heap b.1 b.1 b.2 := by
  obtain ⟨T, gone, dropped, since, here⟩ := h.here.erased low fewer
  obtain ⟨_, _, _, s4, _⟩ := h.here.below
  have lost : ∀ q ∈ gone, ∃ x ∈ V'.tips.list, q = (x, 40) := by
    rcases dropped with ⟨_, _, rfl⟩ | ⟨xs, x, ys, order, _, _, _, rfl⟩
    · simp
    · exact List.forall_mem_singleton.mpr ⟨x, by simp [order], rfl⟩
  refine ⟨T, gone, dropped, { h with
    same := h.same.trans same
    here := here
    narrowed := h.narrowed.dropped dropped.sub (fun x mem => ?_) bad
    trail := h.further since lost (List.forall_mem_cons.mpr ⟨⟨_, .head _, low⟩, fun q mem =>
      ⟨q, ?_, .refl⟩⟩) }, fun b part off _ lt =>
        since.keeps.byte (used_part (h.here.used S (.head _)) part) (fun q mem => ?_) lt⟩
  · by_cases same : V'.key x = k
    · exact .inr same
    · exact .inl ((dropped.mem x).mpr ⟨mem, same⟩)
  · simp only [movingParts, List.mem_cons, List.mem_append]
    exact .inr (.inr (.inl mem))
  · have clear (q : Word × Nat) (mem : q ∈ setParts (K.state + 160#64) V'.tips.list) :
        Apart b q := (s4 q mem).mono part
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨x, node, rfl⟩ := lost q mem
      exact (clear _ (node_part node)).symm.reads
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact off.reads
      · exact (clear q mem).symm.reads

/-- The program marks an entry that the node cannot follow, and it adds the entry to the set of
changed entries. -/
theorem Choosing.noted (h : Choosing p H S K V m V' c mid) {D : Shape}
    {key : Word → Word} (step : Since H [] W d mid heap) (small : d ≤ 1)
    (inside : ∀ q ∈ W, ∃ s ∈ movingParts S K V', Part q s) (same : Frozen p mid heap)
    (here : SelectionAt p H S K (V'.mark e D key) heap) (known : e ∈ K.known)
    (clean : V'.status e &&& 96#64 = 0#64) (bad : ¬Usable K.tree V.active V.status e)
    (mem : e ∈ D.list.map key) (more : ∀ k ∈ V'.changed.list.map V'.changedKey, k ∈ D.list.map key)
    (fresh : ∀ y ∈ D.list, y ∈ V'.changed.list ∨ Unused H mid (y, 40)) :
    Choosing p H S K V m (V'.mark e D key) (c + 1) heap where
  same := h.same.trans same
  here := here
  narrowed := h.narrowed.marked bad mem more
  trail := h.further (step.less small) (by simp) inside
  anew := fun y mem => (fresh y mem).elim (h.anew y) fun new => .inr (new.anew h.trail)
  cost := by
    have nodup : K.known.Nodup := h.here.beside.2.2.2.2.2.imp fun gap =>
      apart_ne gap (by decide) (by decide)
    rw [Nat.add_assoc, Nat.add_comm 1, unmarked_mark nodup known clean, h.cost]
  stored := fun x listed => by
    by_cases same : x = e
    · subst same
      rw [show (V'.mark x D key).status x = V'.status x ||| 64#64 from Function.update_self ..]
      have := h.stored x listed
      generalize V'.status x = w at *
      bv_decide
    · rw [show (V'.mark e D key).status x = V'.status x from Function.update_of_ne same _ _]
      exact h.stored x listed

end BtcLean.Impl.ISA.X86.Chain
