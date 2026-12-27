import BtcLean.Impl.ISA.BlockRules.Periods
import BtcLean.Impl.ISA.RV64.Chain.PeriodFacts

/-!
  # The last blocks of the periods in btcd's memory

  The period `j` is the one that is `j` periods before the end of the chain.

  Checked claims:
  * `PeriodFacts.block`: the last block of a period, its parent and what the index knows.
  * `PeriodFacts.none`: there is no block behind the first period.
  * `PeriodBlock.code`: the state behind this block.
  * `PeriodBlock.valid`: a map with right states stays right with the state of this block.
  * `PeriodBlock.read`: such a map has the right state for this block.
  * `insert_card`: it gets at most one more entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus Go BlockRules

/-- The chain `x :: y :: l` ends with the last block of the period `j`. -/
structure PeriodBlock (G : Program) (S : Given) (J : PeriodSite) (j : Nat) (x y : BlockHeader)
    (l : List BlockHeader) : Prop where
  /-- The chain. -/
  eq : J.chain.drop (j * J.period) = x :: y :: l
  /-- The node of the block. -/
  chain : ChainAt G S (back S J.a (j * J.period)) (x :: y :: l)
  /-- The index knows the block. -/
  known : J.T x.hash = x :: y :: l
  /-- It knows the parent. -/
  parent : J.T y.hash = y :: l
  /-- The blocks fill the periods. -/
  len : l.length + 2 = (J.count - j) * J.period
  /-- The heights are small. -/
  low : l.length + 2 < 2 ^ 31

variable {G : Program} {S : Given} {V : IndexView} {J : PeriodSite} {r : Nat → Word} {j : Nat}
  {x y : BlockHeader} {l : List BlockHeader} {c : Finmap fun _ : List (BitVec 8) => Nat}

/-- The last block of a period. -/
theorem PeriodFacts.block (h : PeriodFacts G S V J r) (lt : j < J.count) :
    ∃ x y l, PeriodBlock G S J j x y l := by
  have two := h.two
  have low := h.low
  have len : (J.chain.drop (j * J.period)).length = (J.count - j) * J.period := by
    rw [List.length_drop, h.len, ← Nat.sub_mul]
  have some : J.period ≤ (J.count - j) * J.period := Nat.le_mul_of_pos_left _ (by omega)
  have full : j * J.period ≤ J.chain.length := by
    rw [h.len]
    exact Nat.mul_le_mul_right _ lt.le
  have chain := h.nodes.drop full
  have known := h.known
  rw [← List.take_append_drop (j * J.period) J.chain] at known
  rw [List.length_drop] at len
  obtain ⟨x, t, eq⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (l := J.chain.drop (j * J.period)) (by rw [List.length_drop]; omega))
  have size := congrArg List.length eq
  rw [List.length_drop, List.length_cons] at size
  obtain ⟨y, l, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (l := t) (by omega))
  rw [List.length_cons] at size
  rw [eq] at chain known
  exact ⟨x, y, l, eq, chain, known _ _ _ rfl,
    known (J.chain.take (j * J.period) ++ [x]) y l (by simp), by omega, by omega⟩

/-- There is no block behind the first period. -/
theorem PeriodFacts.none (h : PeriodFacts G S V J r) : back S J.a (J.count * J.period) = 0#64 := by
  have chain := h.nodes.drop h.len.ge
  rwa [List.drop_of_length_le h.len.le, ChainAt] at chain

/-- The state behind the last block of a period. -/
theorem PeriodBlock.code (h : PeriodBlock G S J j x y l) :
    J.code x.hash = stateCode (periodState J.F J.period J.threshold J.chain j) := by
  rw [PeriodSite.code, periodState, h.known, h.eq]

/-- The state of this block can go into the map. -/
theorem PeriodBlock.valid (h : PeriodBlock G S J j x y l) {s : Nat}
    (state : s = stateCode (periodState J.F J.period J.threshold J.chain j))
    (old : ∀ b s, c.lookup b = some s → ∃ H, b = hashKey H ∧ J.T H ≠ [] ∧ s = J.code H) :
    ∀ b s', (c.insert (hashKey x.hash) s).lookup b = some s' →
      ∃ H, b = hashKey H ∧ J.T H ≠ [] ∧ s' = J.code H := fun b s' found => by
  by_cases same : b = hashKey x.hash
  · rw [same, Finmap.lookup_insert, Option.some.injEq] at found
    refine ⟨x.hash, same, ?_⟩
    rw [h.known, h.code, ← state, found]
    exact ⟨List.cons_ne_nil _ _, rfl⟩
  · rw [Finmap.lookup_insert_of_ne _ same] at found
    exact old b s' found

/-- The map has the right state for this block. -/
theorem PeriodBlock.read (h : PeriodBlock G S J j x y l) {s : Nat}
    (old : ∀ b s, c.lookup b = some s → ∃ H, b = hashKey H ∧ J.T H ≠ [] ∧ s = J.code H)
    (found : c.lookup (hashKey x.hash) = some s) :
    s = stateCode (periodState J.F J.period J.threshold J.chain j) := by
  obtain ⟨H, same, -, state⟩ := old _ _ found
  rw [state, ← hashKey_injective same, h.code]

/-- One more entry. -/
theorem insert_card {b : List (BitVec 8)} {s : Nat} :
    (c.insert b s).keys.card ≤ c.keys.card + 1 := by
  have : (c.insert b s).keys ⊆ Insert.insert b c.keys := fun a mem => by
    rw [Finmap.mem_keys, Finmap.mem_insert] at mem
    rw [Finset.mem_insert, Finmap.mem_keys]
    exact mem
  exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)

end BtcLean.Impl.ISA.RV64.Chain
