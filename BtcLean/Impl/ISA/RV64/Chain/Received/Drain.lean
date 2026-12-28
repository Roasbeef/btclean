import BtcLean.Impl.Btcd.RiscV.Instruction

/-!
  # The order in which `ReceivedBlockTransactions` takes the blocks

  Core keeps a map from a block to the blocks that wait for it. When a block has all its
  predecessors, Core puts it into a queue. It takes the first block of the queue, moves the blocks
  that wait for it to the end of the queue, and repeats this until the queue is empty. The map is
  a list of pairs here: the block that others wait for, and a waiting block.

  Checked claims:
  * `drain_cons`: the first block, then the order for the rest of the queue with the blocks that
    waited for it.
  * `drain_mem`: each block that is taken was in the queue or waited in the map.
  * `drain_queue`: each block of the queue is taken.
  * `drain_waiting`: a block that waits for a taken block is taken.
  * `split_waiting`: the two parts of a map in the order of its keys.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The blocks that wait for `e`, in the order of the map. -/
def waitingFor (U : List (Word × Word)) (e : Word) : List Word :=
  (U.filter fun x => x.1 = e).map Prod.snd

/-- The map without the blocks that wait for `e`. -/
def without (U : List (Word × Word)) (e : Word) : List (Word × Word) :=
  U.filter fun x => x.1 ≠ e

/-- The blocks that wait for `e` and the others are all of the map. -/
theorem waiting_length (U : List (Word × Word)) (e : Word) :
    (without U e).length + (waitingFor U e).length = U.length := by
  induction U with
  | nil => rfl
  | cons x U ih =>
    by_cases same : x.1 = e
    · simp [without, waitingFor, same] at ih ⊢
      omega
    · simp [without, waitingFor, same] at ih ⊢
      omega

/-- The blocks that are taken, in order, from the map `U` and the queue `Q`. -/
def drain (U : List (Word × Word)) : List Word → List Word
  | [] => []
  | e :: Q => e :: drain (without U e) (Q ++ waitingFor U e)
termination_by Q => U.length + Q.length
decreasing_by
  have := waiting_length U e
  simp only [List.length_append, List.length_cons]
  omega

/-- The blocks that are still waiting at the end. -/
def stuck (U : List (Word × Word)) : List Word → List (Word × Word)
  | [] => U
  | e :: Q => stuck (without U e) (Q ++ waitingFor U e)
termination_by Q => U.length + Q.length
decreasing_by
  have := waiting_length U e
  simp only [List.length_append, List.length_cons]
  omega

variable {U : List (Word × Word)} {Q : List Word} {e x : Word}

/-- The first block, then the order for the rest of the queue with the blocks that waited for
it. -/
theorem drain_cons : drain U (e :: Q) = e :: drain (without U e) (Q ++ waitingFor U e) := by
  rw [drain]

/-- The blocks that are still waiting after the first block of the queue. -/
theorem stuck_cons : stuck U (e :: Q) = stuck (without U e) (Q ++ waitingFor U e) := by
  rw [stuck]

/-- A block that waits for `e` is in the map. -/
theorem waiting_mem (mem : x ∈ waitingFor U e) : (e, x) ∈ U := by
  obtain ⟨⟨a, b⟩, found, rfl⟩ := List.mem_map.mp mem
  obtain ⟨inside, same⟩ := List.mem_filter.mp found
  obtain rfl : a = e := of_decide_eq_true same
  exact inside

/-- A block in the map waits for `e`. -/
theorem mem_waiting (mem : (e, x) ∈ U) : x ∈ waitingFor U e :=
  List.mem_map.mpr ⟨(e, x), List.mem_filter.mpr ⟨mem, decide_eq_true rfl⟩, rfl⟩

/-- Each block that is taken was in the queue or waited in the map. -/
theorem drain_mem (U : List (Word × Word)) (Q : List Word) :
    ∀ x ∈ drain U Q, x ∈ Q ∨ x ∈ U.map Prod.snd := by
  induction U, Q using drain.induct with
  | case1 U => simp [drain]
  | case2 U e Q ih =>
    intro x mem
    rw [drain_cons] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl (.head _)
    rcases ih x mem with mem | mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact .inl (.tail _ mem)
      · exact .inr (List.mem_map.mpr ⟨(e, x), waiting_mem mem, rfl⟩)
    · exact .inr ((List.filter_sublist.map _).mem mem)

/-- Each block of the queue is taken. -/
theorem drain_queue (U : List (Word × Word)) (Q : List Word) : ∀ x ∈ Q, x ∈ drain U Q := by
  induction U, Q using drain.induct with
  | case1 U => simp
  | case2 U e Q ih =>
    intro x mem
    rw [drain_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · exact .tail _ (ih x (List.mem_append_left _ mem))

/-- A block that waits for a taken block is taken. -/
theorem drain_waiting (U : List (Word × Word)) (Q : List Word) :
    ∀ e ∈ drain U Q, ∀ x, (e, x) ∈ U → x ∈ drain U Q := by
  induction U, Q using drain.induct with
  | case1 U => simp [drain]
  | case2 U a Q ih =>
    intro e mem x wait
    rw [drain_cons] at mem ⊢
    by_cases same : e = a
    · subst same
      exact .tail _ (drain_queue _ _ x (List.mem_append_right _ (mem_waiting wait)))
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact absurd rfl same
      exact .tail _ (ih e mem x (List.mem_filter.mpr ⟨wait, decide_eq_true same⟩))

/-- Let the map be the pairs of a list of nodes in the order of their keys: `xs` with smaller
keys, `ys` with the key `e` and `zs` with larger keys. Then the values of `ys` wait for `e`, and
the map without them has the pairs of `xs` and `zs`. -/
theorem split_waiting (key val : Word → Word) {xs ys zs : List Word}
    (less : ∀ a ∈ xs, (key a).toNat < e.toNat) (equal : ∀ a ∈ ys, key a = e)
    (more : ∀ a ∈ zs, e.toNat < (key a).toNat) :
    waitingFor ((xs ++ ys ++ zs).map fun a => (key a, val a)) e = ys.map val ∧
      without ((xs ++ ys ++ zs).map fun a => (key a, val a)) e =
        (xs ++ zs).map fun a => (key a, val a) := by
  have low : ∀ a ∈ xs, key a ≠ e := fun a mem same => Nat.lt_irrefl _ (same ▸ less a mem)
  have high : ∀ a ∈ zs, key a ≠ e := fun a mem same => Nat.lt_irrefl _ (same ▸ more a mem)
  have none (l : List Word) (all : ∀ a ∈ l, key a ≠ e) :
      (l.filter fun a => decide (key a = e)) = [] ∧
        (l.filter fun a => !decide (key a = e)) = l :=
    ⟨List.filter_eq_nil_iff.mpr fun a mem => by simpa using all a mem,
      List.filter_eq_self.mpr fun a mem => by simpa using all a mem⟩
  have every : (ys.filter fun a => decide (key a = e)) = ys ∧
      (ys.filter fun a => !decide (key a = e)) = [] :=
    ⟨List.filter_eq_self.mpr fun a mem => by simpa using equal a mem,
      List.filter_eq_nil_iff.mpr fun a mem => by simpa using equal a mem⟩
  have first : ((fun x : Word × Word => decide (x.1 = e)) ∘ fun a => (key a, val a)) =
      fun a => decide (key a = e) := rfl
  have second : ((fun x : Word × Word => decide (x.1 ≠ e)) ∘ fun a => (key a, val a)) =
      fun a => !decide (key a = e) := by
    funext a
    simp
  constructor
  · rw [waitingFor, List.filter_map, first, List.filter_append, List.filter_append,
      (none xs low).1, every.1, (none zs high).1, List.nil_append, List.append_nil, List.map_map]
    rfl
  · rw [without, List.filter_map, second, List.filter_append, List.filter_append,
      (none xs low).2, every.2, (none zs high).2, List.append_nil]

end BtcLean.Impl.ISA.RV64.Chain
