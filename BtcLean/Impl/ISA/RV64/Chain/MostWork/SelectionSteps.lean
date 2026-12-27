import BtcLean.Impl.ISA.RV64.Chain.EntrySet.Extended
import BtcLean.Impl.ISA.RV64.Chain.MostWork.SelectionStep
import BtcLean.Impl.ISA.RV64.Chain.Tips.TipErase

/-!
  # The single steps of the choice of the best chain in Core on RV64

  Checked claims:
  * `SelectionAt.across`, `SelectionAt.aside`, `SelectionAt.quiet`: a function used the stack or
    other memory, and it may have returned other blocks.
  * `SelectionAt.blamed`: the program stored the best failed entry.
  * `SelectionAt.marked`: the program stored the status of an entry.
  * `SelectionAt.noted`: the program added an entry to the set of changed entries.
  * `SelectionAt.fewer`, `SelectionAt.erased`: the program removed candidates.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {S Q : Word × Nat} {K : ChainPlace}
  {V : ChainView} {T : Shape} {key : Word → Word} {k x e : Word} {m heap : Memory}
  {W : List (Word × Nat)} {c : Nat}

/-- The number of nodes is a part of the set. -/
private theorem count_part {h : Word} : Part (h + 192#64, 8) (h + 160#64, 40) := by region

/-- The status is a part of the entry. -/
private theorem status_part {e : Word} : Part (e + 88#64, 4) (e, 152) :=
  .at_ (s := (e, 152)) 88#64 4 (Nat.le_of_ble_eq_true rfl)

/-- The state survives a step that returns other blocks and uses a part of the stack and ranges
outside the state. -/
theorem SelectionAt.across {gone : List (Word × Nat)} (h : SelectionAt p H S K V m)
    (step : Since H gone W c m heap) (some : ∀ b ∈ gone, 0 < b.2)
    (away : ∀ b ∈ gone, ∀ r ∈ selectionParts S K V, Apart b r)
    (inside : ∀ q ∈ W, Part q S ∨ ∀ r ∈ selectionParts S K V, Apart q r) :
    SelectionAt p H S K V heap := by
  have off (q : Word × Nat) (mem : q ∈ gone ++ W) (r : Word × Nat)
      (own : r ∈ selectionParts S K V) (gap : Apart S r) : Apart q r :=
    (List.mem_append.mp mem).elim (fun mem => away q mem r own) fun mem =>
      (inside q mem).elim (fun part => gap.mono part) fun other => other r own
  have copy {a : Word} {n : Nat} (own : (a, n) ∈ selectionParts S K V) (gap : Apart S (a, n)) :
      Copy m heap a a n := fun _ lt =>
    step.keeps.byte (h.used _ own) (fun q mem => (off q mem _ own gap).reads) lt
  have tips (r : Word × Nat) (own : r ∈ setParts (K.state + 160#64) V.tips.list) :
      r ∈ selectionParts S K V := by simp [selectionParts, own]
  have dirty (r : Word × Nat) (own : r ∈ setParts (K.manager + 128#64) V.changed.list) :
      r ∈ selectionParts S K V := by simp [selectionParts, own]
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h.below
  have fields : Copy m heap (K.state + 72#64) (K.state + 72#64) 32 :=
    copy (by simp [selectionParts]) s1
  have array : Copy m heap V.array V.array (8 * V.active.length) :=
    copy (by simp [selectionParts]) s2
  have slot : Copy m heap (K.chainman + 24#64) (K.chainman + 24#64) 8 :=
    copy (by simp [selectionParts]) s3
  have object : Copy m heap (K.state + 160#64) (K.state + 160#64) 40 :=
    copy (tips _ (.head _)) (s4 _ (.head _))
  exact { h with
    tips := h.tips.across step some fun q mem r own => off q mem r (tips r own) (s4 r own)
    count := by
      have old := h.count
      rv_fact
    changed := h.changed.across step some fun q mem r own =>
      off q mem r (dirty r own) (s5 r own)
    entries := fun e mem => by
      have entry := copy (a := e) (by simp [selectionParts, mem]) (s6 e mem)
      have old := (h.entries e mem).status
      exact (h.entries e mem).copied (by
        simpa using copy_slice (o := 0) (k := 88) entry (by decide))
        (copy_slice (o := 92) entry (by decide)) (by rv_fact)
    manager := by
      have old := h.manager
      rv_fact
    chainman := by
      have old := h.chainman
      rv_fact
    first := by
      have old := h.first
      rv_fact
    last := by
      have old := h.last
      rv_fact
    items := fun i e item => by
      have lt : i < V.active.length := (List.getElem?_eq_some_iff.mp item).1
      have := copy_slice (o := 8 * i) (k := 8) array (by omega)
      have old := h.items i e item
      rv_fact
    worst := by
      have old := h.worst
      rv_fact
    used := List.forall_mem_cons.mpr ⟨fun j lt => step.used _ (h.used S (.head _) j lt)
      (outside_iff.mpr fun b mem hit => away b mem S (.head _) _ hit (hits_offset lt)),
      fun q mem j lt => step.used _ (h.used q (.tail _ mem) j lt) (outside_iff.mpr fun b own hit =>
        away b own q (.tail _ mem) _ hit (hits_offset lt))⟩ }

/-- A function that uses a part of the stack and ranges outside the state changes nothing. -/
theorem SelectionAt.aside (h : SelectionAt p H S K V m) (step : Since H [] W c m heap)
    (inside : ∀ q ∈ W, Part q S ∨ ∀ r ∈ selectionParts S K V, Apart q r) :
    SelectionAt p H S K V heap := h.across step (by simp) (by simp) inside

/-- A function that uses a part of the stack changes nothing. -/
theorem SelectionAt.quiet (h : SelectionAt p H S K V m) (step : Since H [] W c m heap)
    (inside : ∀ q ∈ W, Part q S) : SelectionAt p H S K V heap :=
  h.aside step fun q mem => .inl (inside q mem)

/-- The program stores the known entry `x` as the best failed entry. -/
theorem SelectionAt.blamed (h : SelectionAt p H S K V m)
    (stores : Changes [(K.chainman + 24#64, 8)] m heap)
    (value : readLE heap (K.chainman + 24#64) 8 = x) (mem : x ∈ K.known) :
    SelectionAt p H S K { V with worst := x } heap ∧
      Since H [] [(K.chainman + 24#64, 8)] 0 m heap := by
  obtain ⟨_, _, _, _, _, s6⟩ := h.below
  obtain ⟨b1, b2, b3, _, _, _⟩ := h.beside
  have step : Since H [] [(K.chainman + 24#64, 8)] 0 m heap := .changes stores
    (List.forall_mem_singleton.mpr (h.used (K.chainman + 24#64, 8) (by simp [selectionParts])))
  refine ⟨h.step (T := V.tips) (D := V.changed) (key := V.changedKey) (s := V.status) step
    (List.forall_mem_singleton.mpr ⟨(K.chainman + 24#64, 8), .tail _ (.head _), .refl⟩) (by simp)
    (h.tips.since step (List.forall_mem_singleton.mpr b1)) (.refl _) ?_
    (h.changed.since step (List.forall_mem_singleton.mpr b2)) (fun y mem => .inl mem)
    (fun e mem => ?_) value fun _ => ⟨?_, ?_⟩, step⟩
  · have := changes_copy stores (List.forall_mem_singleton.mpr
      ((b1 _ (.head _)).mono_right count_part))
    have old := h.count
    rv_fact
  · have := changes_copy stores (List.forall_mem_singleton.mpr
      ((b3 e mem).mono_right status_part))
    have old := (h.entries e mem).status
    rv_fact
  · have := (h.entries x mem).shown
    region
  · exact (s6 x mem).mono_right (.at_ (s := (x, 152)) 40#64 32 (Nat.le_of_ble_eq_true rfl))

/-- The program stores the status of the entry `e`. -/
theorem SelectionAt.marked (h : SelectionAt p H S K V m)
    (stores : Changes [(e + 88#64, 4)] m heap) (value : readLE heap (e + 88#64) 4 = x)
    (mem : e ∈ K.known) :
    SelectionAt p H S K { V with status := Function.update V.status e x } heap ∧
      Since H [] [(e + 88#64, 4)] 0 m heap := by
  obtain ⟨_, _, b3, b4, b5, b6⟩ := h.beside
  have turn : Std.Symm Apart := ⟨fun _ _ gap => gap.symm⟩
  have step : Since H [] [(e + 88#64, 4)] 0 m heap := .changes stores
    (List.forall_mem_singleton.mpr
      (used_part (h.used (e, 152) (by simp [selectionParts, mem])) status_part))
  have tips (q : Word × Nat) (inside : q ∈ setParts (K.state + 160#64) V.tips.list) :
      Apart (e + 88#64, 4) q := (((b4 q inside).2 e mem).mono_right status_part).symm
  refine ⟨h.step (T := V.tips) (D := V.changed) (key := V.changedKey) (best := V.worst) step
    (List.forall_mem_singleton.mpr ⟨(e + 88#64, 4), ?_, .refl⟩) (by simp)
    (h.tips.since step (List.forall_mem_singleton.mpr tips)) (.refl _) ?_
    (h.changed.since step (List.forall_mem_singleton.mpr fun q inside =>
      ((b5 q inside e mem).mono_right status_part).symm)) (fun y mem => .inl mem)
    (fun y other => ?_) ?_ h.worstAt, step⟩
  · simp only [movingParts, List.mem_cons, List.mem_append, List.mem_map]
    exact .inr (.inr (.inr (.inr ⟨e, mem, rfl⟩)))
  · have := changes_copy stores (List.forall_mem_singleton.mpr
      ((tips _ (.head _)).mono_right count_part))
    have old := h.count
    rv_fact
  · by_cases same : y = e
    · subst same
      rwa [Function.update_self]
    · rw [Function.update_of_ne same, ← (h.entries y other).status]
      have gap : Apart (e, 152) (y, 152) := (List.pairwise_map.mp (b6.map (·, 152) fun _ _ h => h)
        |>.forall mem other (Ne.symm same))
      have := changes_copy stores (List.forall_mem_singleton.mpr
        ((gap.mono status_part).mono_right status_part))
      rv_fact
  · have : Copy m heap (K.chainman + 24#64) (K.chainman + 24#64) 8 := changes_copy stores
      (List.forall_mem_singleton.mpr ((b3 e mem).mono_right status_part).symm)
    have old := h.worst
    rv_fact

/-- The program adds the entry `k` to the set of changed entries. -/
theorem SelectionAt.noted (h : SelectionAt p H S K V m)
    (step : Since H [] (Q :: setParts (K.manager + 128#64) V.changed.list) c m heap)
    (part : Part Q S) (changed : PointersAt p H (K.manager + 128#64) T key heap)
    (grown : Extended H m V.changed V.changedKey k T key) :
    SelectionAt p H S K { V with changed := T, changedKey := key } heap := by
  obtain ⟨_, _, s3, s4, _, s6⟩ := h.below
  obtain ⟨_, b2, _, b4, b5, _⟩ := h.beside
  have tips : ∀ q ∈ Q :: setParts (K.manager + 128#64) V.changed.list,
      ∀ r ∈ setParts (K.state + 160#64) V.tips.list, Apart q r :=
    List.forall_mem_cons.mpr ⟨fun r inside => (s4 r inside).mono part, fun q mem r inside =>
      ((b4 r inside).1 q mem).symm⟩
  refine h.step (T := V.tips) (s := V.status) (best := V.worst) step ?_ (by simp)
    (h.tips.since step tips) (.refl _) ?_ changed ?_ (fun e mem => ?_) ?_ h.worstAt
  · refine List.forall_mem_cons.mpr ⟨⟨S, .head _, part⟩, fun q mem => ⟨q, ?_, .refl⟩⟩
    simp only [movingParts, List.mem_cons, List.mem_append]
    exact .inr (.inr (.inr (.inl mem)))
  · have := step.copy (used_part h.tips.taken count_part) fun q mem =>
      (tips q mem _ (.head _)).mono_right count_part
    have old := h.count
    rv_fact
  · obtain ⟨_, a, perm, new⟩ := grown
    intro y mem
    rcases List.mem_cons.mp (perm.mem_iff.mp mem) with rfl | mem
    · exact .inr new
    · exact .inl mem
  · have := step.copy (used_part (h.used (e, 152) (by simp [selectionParts, mem])) status_part)
      (List.forall_mem_cons.mpr ⟨((s6 e mem).mono part).mono_right status_part,
        fun q inside => (b5 q inside e mem).mono_right status_part⟩)
    have old := (h.entries e mem).status
    rv_fact
  · have : Copy m heap (K.chainman + 24#64) (K.chainman + 24#64) 8 :=
      step.copy (h.used (K.chainman + 24#64, 8) (by simp [selectionParts]))
        (List.forall_mem_cons.mpr ⟨s3.mono part, fun q inside => (b2 q inside).symm⟩)
    have old := h.worst
    rv_fact

/-- The program removes nodes from the set of candidates and returns them. -/
theorem SelectionAt.fewer {gone : List (Word × Nat)} (h : SelectionAt p H S K V m)
    (part : Part Q S) (lost : ∀ q ∈ gone, ∃ x ∈ V.tips.list, q = (x, 40))
    (sub : T.list.Sublist V.tips.list) (tips : NodesAt p H (K.state + 160#64) T V.key heap)
    (count : readLE heap (K.state + 160#64 + 32#64) 8 = BitVec.ofNat 64 T.list.length)
    (step : Since H gone (Q :: setParts (K.state + 160#64) V.tips.list) c m heap) :
    SelectionAt p H S K { V with tips := T } heap := by
  obtain ⟨_, _, s3, _, s5, s6⟩ := h.below
  obtain ⟨b1, _, _, b4, _, _⟩ := h.beside
  have moves {r : Word × Nat} (one : Apart S r)
      (two : ∀ q ∈ setParts (K.state + 160#64) V.tips.list, Apart q r) :
      ∀ q ∈ gone ++ Q :: setParts (K.state + 160#64) V.tips.list, Apart q r :=
    List.forall_mem_append.mpr ⟨fun q mem => by
      obtain ⟨x, inside, rfl⟩ := lost q mem
      exact two _ (node_part inside), List.forall_mem_cons.mpr ⟨one.mono part, two⟩⟩
  have copy {a : Word} {n : Nat} (own : H.Owned m a n) (one : Apart S (a, n))
      (two : ∀ q ∈ setParts (K.state + 160#64) V.tips.list, Apart q (a, n)) :
      Copy m heap a a n := fun _ lt =>
    step.keeps.byte own (fun q mem => (moves one two q mem).reads) lt
  refine h.step (T := T) (D := V.changed) (key := V.changedKey) (s := V.status)
    (best := V.worst) step ?_ lost tips sub ?_ (h.changed.across step ?_ fun q mem r own =>
      moves (s5 r own) (fun q inside => (b4 q inside).1 r own) q mem) (fun y mem => .inl mem)
    (fun e mem => ?_) ?_ h.worstAt
  · have mine (q : Word × Nat) (mem : q ∈ setParts (K.state + 160#64) V.tips.list) :
        ∃ r ∈ movingParts S K V, Part q r := by
      refine ⟨q, ?_, .refl⟩
      simp only [movingParts, List.mem_cons, List.mem_append]
      exact .inr (.inr (.inl mem))
    refine List.forall_mem_append.mpr ⟨fun q mem => ?_, List.forall_mem_cons.mpr
      ⟨⟨S, .head _, part⟩, mine⟩⟩
    obtain ⟨x, inside, rfl⟩ := lost q mem
    exact mine _ (node_part inside)
  · rwa [BitVec.add_assoc] at count
  · intro q mem
    obtain ⟨x, _, rfl⟩ := lost q mem
    exact (by decide : 0 < 40)
  · have := copy (used_part (h.used (e, 152) (by simp [selectionParts, mem])) status_part)
      ((s6 e mem).mono_right status_part) fun q inside =>
        ((b4 q inside).2 e mem).mono_right status_part
    have old := (h.entries e mem).status
    rv_fact
  · have : Copy m heap (K.chainman + 24#64) (K.chainman + 24#64) 8 :=
      copy (h.used (K.chainman + 24#64, 8) (by simp [selectionParts])) s3
        fun q inside => (b1 q inside).symm
    have old := h.worst
    rv_fact

/-- The program removes the entry `k` from the set of candidates. -/
theorem SelectionAt.erased (h : SelectionAt p H S K V m) (part : Part Q S)
    (fewer : TipErased p H (K.state + 160#64) V.tips V.key k
      (Q :: setParts (K.state + 160#64) V.tips.list) m heap) :
    ∃ T gone, Dropped V.tips V.key k T gone ∧
      Since H gone (Q :: setParts (K.state + 160#64) V.tips.list) 0 m heap ∧
        SelectionAt p H S K { V with tips := T } heap := by
  obtain ⟨T, gone, dropped, tips, count, step⟩ := fewer
  refine ⟨T, gone, dropped, step, h.fewer part ?_ dropped.sub tips count step⟩
  rcases dropped with ⟨_, _, rfl⟩ | ⟨xs, x, ys, order, _, _, _, rfl⟩
  · simp
  · exact List.forall_mem_singleton.mpr ⟨x, by simp [order], rfl⟩

end BtcLean.Impl.ISA.RV64.Chain
