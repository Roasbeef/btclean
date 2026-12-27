import BtcLean.Impl.ISA.RV64.Chain.MostWork.Anew
import BtcLean.Impl.ISA.RV64.Chain.MostWork.Narrowed
import BtcLean.Impl.ISA.RV64.Chain.MostWork.SelectionSteps

/-!
  # The state during the choice of the best chain in Core on RV64

  Checked claims:
  * `SelectSaved.copied`: the saved registers survive a step that keeps the frame.
  * `Selecting.quiet`, `Selecting.blamed`, `Selecting.erased`, `Selecting.noted`: the state
    survives the steps of the program.
  * `Selecting.left`: the allocator has room for a node for each entry without a mark.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The host, the code, the saved registers and the copy of the guard. -/
def SelectSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (heap : Memory) : Prop :=
  Host p lib cell heap ∧ ChainCode p heap ∧
    readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
    readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
    readLE heap (r 2 - 40#64) 8 = r 19 ∧ readLE heap (r 2 - 48#64) 8 = r 20 ∧
    readLE heap (r 2 - 56#64) 8 = r 21 ∧ readLE heap (r 2 - 64#64) 8 = r 22 ∧
    readLE heap (r 2 - 72#64) 8 = r 23 ∧ readLE heap (r 2 - 80#64) 8 = r 24 ∧
    readLE heap (r 2 - 88#64) 8 = r 25 ∧ readLE heap (r 2 - 96#64) 8 = r 26 ∧
    readLE heap (r 2 - 104#64) 8 = r 27 ∧ readLE heap (r 2 - 120#64) 8 = readLE heap cell 8

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell e k : Word} {K : ChainPlace}
  {V V' : ChainView} {r : Nat → Word} {m mid heap : Memory} {W : List (Word × Nat)} {c d : Nat}

/-- They survive a step that keeps the frame. -/
theorem SelectSaved.copied (saved : SelectSaved p lib cell r mid) (same : Frozen p mid heap)
    (frame : Copy mid heap (r 2 - 120#64) (r 2 - 120#64) 120) :
    SelectSaved p lib cell r heap := by
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := saved
  have guard : Copy mid heap cell cell 8 := fixed_copy same host.guardFixed
  exact ⟨host.frozen same, code.frozen same, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact⟩

/-- The number of entries without a flag for a failed block or ancestor. -/
def unmarked (K : ChainPlace) (V : ChainView) : Nat :=
  K.known.countP fun e => V.status e &&& 96#64 = 0#64

/-- The stack of the function and of the functions that it calls. -/
abbrev selectStack (r : Nat → Word) : Word × Nat := (r 2 - 4496#64, 4496)

/-- The candidates that the program may return to the allocator. -/
abbrev tipBlocks (V : ChainView) : List (Word × Nat) := V.tips.list.map (·, 40)

/-- The memory was `m` at the start, with the state `V`. Now it has the state `V'`, and the
program has requested at most `c` blocks. -/
structure Selecting (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (K : ChainPlace) (V : ChainView) (r : Nat → Word) (m : Memory) (V' : ChainView) (c : Nat)
    (heap : Memory) : Prop where
  /-- The frame. -/
  saved : SelectSaved p lib cell r heap
  /-- The read-only bytes are the same. -/
  same : Frozen p m heap
  /-- The state in memory. -/
  here : SelectionAt p H (selectStack r) K V' heap
  /-- What the program did to the candidates. -/
  narrowed : Narrowed K V V'
  /-- What it did to the memory. -/
  trail : Since H (tipBlocks V) (movingParts (selectStack r) K V) c m heap
  /-- The nodes of the set of changed entries are from the start, or they are new. -/
  anew : ∀ y ∈ V'.changed.list, y ∈ V.changed.list ∨ Anew H (tipBlocks V) m (y, 40)
  /-- Each request belongs to a new mark. -/
  cost : c + unmarked K V' = unmarked K V
  /-- The node has the blocks. -/
  stored : ∀ e ∈ K.known, V'.status e &&& 8#64 ≠ 0#64

/-- The allocator has room for a node for each entry without a mark. -/
theorem Selecting.left (h : Selecting p lib H cell K V r m V' c heap)
    (room : ∃ k, H.room m (k + unmarked K V)) : ∃ k, H.room heap (k + unmarked K V') := by
  obtain ⟨k, room⟩ := room
  exact ⟨k, h.trail.room _ (by rwa [Nat.add_assoc, Nat.add_comm _ c, h.cost])⟩

/-- A step that changes ranges that may change continues the run. -/
theorem Selecting.further {gone : List (Word × Nat)}
    (h : Selecting p lib H cell K V r m V' c mid) (step : Since H gone W d mid heap)
    (lost : ∀ q ∈ gone, ∃ x ∈ V'.tips.list, q = (x, 40))
    (inside : ∀ q ∈ W, ∃ s ∈ movingParts (selectStack r) K V', Part q s) :
    Since H (tipBlocks V) (movingParts (selectStack r) K V) (c + d) m heap := by
  refine (h.trail.join (Q := movingParts (selectStack r) K V') (step.parts inside)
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

/-- A function that uses the stack below the frame changes nothing. -/
theorem Selecting.quiet (h : Selecting p lib H cell K V r m V' c mid) (step : Changes W mid heap)
    (inside : ∀ q ∈ W, Part q (r 2 - 4496#64, 4376)) (same : Frozen p mid heap) :
    Selecting p lib H cell K V r m V' c heap := by
  have low : Part (r 2 - 4496#64, 4376) (selectStack r) := .head (by decide)
  have taken := h.here.used (selectStack r) (.head _)
  have since : Since H [] W 0 mid heap := .changes step fun q mem =>
    used_part taken ((inside q mem).trans low)
  exact { h with
    saved := h.saved.copied same (changes_copy step fun q mem =>
      (show Apart (r 2 - 4496#64, 4376) (r 2 - 120#64, 120) by region).mono (inside q mem))
    same := h.same.trans same
    here := h.here.quiet since fun q mem => (inside q mem).trans low
    trail := h.further since (by simp) fun q mem => ⟨_, .head _, (inside q mem).trans low⟩ }

/-- The program reports a failed entry. -/
theorem Selecting.blamed (h : Selecting p lib H cell K V r m V' c mid)
    (stores : Changes [(K.chainman + 24#64, 8)] mid heap) (same : Frozen p mid heap)
    (value : readLE heap (K.chainman + 24#64) 8 = e) (mem : e ∈ K.known)
    (bad : ¬Usable K.tree V.active V.status e) :
    Selecting p lib H cell K V r m { V' with worst := e } c heap := by
  obtain ⟨here, since⟩ := h.here.blamed stores value mem
  obtain ⟨_, _, s3, _⟩ := h.here.below
  exact { h with
    saved := h.saved.copied same (changes_copy stores (List.forall_mem_singleton.mpr
      (s3.mono (show Part (r 2 - 120#64, 120) (selectStack r) by region)).symm))
    same := h.same.trans same
    here := here
    narrowed := h.narrowed.blamed mem bad
    trail := h.further since (by simp) (List.forall_mem_singleton.mpr
      ⟨_, .tail _ (.head _), .refl⟩) }

/-- The program removes a candidate that the node cannot follow. -/
theorem Selecting.erased (h : Selecting p lib H cell K V r m V' c mid)
    (same : Frozen p mid heap)
    (fewer : TipErased p H (K.state + 160#64) V'.tips V'.key k
      ((r 2 - 4496#64, 4288) :: setParts (K.state + 160#64) V'.tips.list) mid heap)
    (bad : ¬Usable K.tree V.active V.status k) :
    ∃ T gone, Dropped V'.tips V'.key k T gone ∧
      Selecting p lib H cell K V r m { V' with tips := T } c heap ∧
        Copy mid heap (r 2 - 208#64) (r 2 - 208#64) 208 := by
  have low : Part (r 2 - 4496#64, 4288) (selectStack r) := .head (by decide)
  obtain ⟨T, gone, dropped, since, here⟩ := h.here.erased low fewer
  obtain ⟨_, _, _, s4, _⟩ := h.here.below
  have top : Part (r 2 - 208#64, 208) (selectStack r) := by region
  have lost : ∀ q ∈ gone, ∃ x ∈ V'.tips.list, q = (x, 40) := by
    rcases dropped with ⟨_, _, rfl⟩ | ⟨xs, x, ys, order, _, _, _, rfl⟩
    · simp
    · exact List.forall_mem_singleton.mpr ⟨x, by simp [order], rfl⟩
  have frame : Copy mid heap (r 2 - 208#64) (r 2 - 208#64) 208 := fun _ lt =>
    since.keeps.byte (used_part (h.here.used (selectStack r) (.head _)) top) (fun q mem => by
      have clear (q : Word × Nat) (mem : q ∈ setParts (K.state + 160#64) V'.tips.list) :
          Apart (r 2 - 208#64, 208) q := (s4 q mem).mono top
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨x, node, rfl⟩ := lost q mem
        exact (clear _ (node_part node)).symm.reads
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact (show Apart (r 2 - 4496#64, 4288) (r 2 - 208#64, 208) by region).reads
        · exact (clear q mem).symm.reads) lt
  have high : Copy mid heap (r 2 - 120#64) (r 2 - 120#64) 120 := by
    have := copy_slice (o := 88) (k := 120) frame (by decide)
    rwa [show r 2 - 208#64 + BitVec.ofNat 64 88 = r 2 - 120#64 by bv_decide] at this
  refine ⟨T, gone, dropped, { h with
    saved := h.saved.copied same high
    same := h.same.trans same
    here := here
    narrowed := h.narrowed.dropped dropped.sub (fun x mem => ?_) bad
    trail := h.further since lost (List.forall_mem_cons.mpr ⟨⟨_, .head _, low⟩, fun q mem =>
      ⟨q, ?_, .refl⟩⟩) }, frame⟩
  · by_cases same : V'.key x = k
    · exact .inr same
    · exact .inl ((dropped.mem x).mpr ⟨mem, same⟩)
  · simp only [movingParts, List.mem_cons, List.mem_append]
    exact .inr (.inr (.inl mem))

/-- The state after the mark on the entry `e`. -/
abbrev ChainView.mark (V : ChainView) (e : Word) (D : Shape) (key : Word → Word) : ChainView :=
  { V with
    status := Function.update V.status e (V.status e ||| 64#64)
    changed := D
    changedKey := key }

/-- A mark is new on an entry without a flag. -/
theorem unmarked_mark {D : Shape} {key : Word → Word} (nodup : K.known.Nodup)
    (mem : e ∈ K.known) (clean : V.status e &&& 96#64 = 0#64) :
    unmarked K (V.mark e D key) + 1 = unmarked K V := by
  have flag : ¬(V.status e ||| 64#64) &&& 96#64 = 0#64 := by
    generalize V.status e = x
    bv_decide
  have rest : (K.known.erase e).countP (fun x => (V.mark e D key).status x &&& 96#64 = 0#64) =
      (K.known.erase e).countP fun x => V.status x &&& 96#64 = 0#64 := by
    refine List.countP_congr fun x inside => ?_
    rw [show (V.mark e D key).status x = V.status x from
      Function.update_of_ne (nodup.mem_erase_iff.mp inside).1 _ _]
  have order := List.perm_cons_erase mem
  rw [unmarked, unmarked, order.countP_eq, order.countP_eq, List.countP_cons, List.countP_cons,
    rest, show (V.mark e D key).status e = V.status e ||| 64#64 from Function.update_self ..,
    ite_eq_right (by simpa using flag), ite_eq_left (by simpa using clean)]

/-- The program marks an entry that the node cannot follow, and it adds the entry to the set of
changed entries. -/
theorem Selecting.noted (h : Selecting p lib H cell K V r m V' c mid) {D : Shape}
    {key : Word → Word} (step : Since H [] W d mid heap) (small : d ≤ 1)
    (inside : ∀ q ∈ W, ∃ s ∈ movingParts (selectStack r) K V', Part q s)
    (same : Frozen p mid heap) (frame : Copy mid heap (r 2 - 120#64) (r 2 - 120#64) 120)
    (here : SelectionAt p H (selectStack r) K (V'.mark e D key) heap) (known : e ∈ K.known)
    (clean : V'.status e &&& 96#64 = 0#64) (bad : ¬Usable K.tree V.active V.status e)
    (mem : e ∈ D.list.map key) (more : ∀ k ∈ V'.changed.list.map V'.changedKey, k ∈ D.list.map key)
    (fresh : ∀ y ∈ D.list, y ∈ V'.changed.list ∨ Unused H mid (y, 40)) :
    Selecting p lib H cell K V r m (V'.mark e D key) (c + 1) heap where
  saved := h.saved.copied same frame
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

end BtcLean.Impl.ISA.RV64.Chain
