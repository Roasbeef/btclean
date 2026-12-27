import BtcLean.Impl.ISA.RV64.Chain.EntrySet.NodesAt
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.RV64.Chain.Tips.RankAt

/-!
  # A search in the set of candidate tips in Core on RV64

  Checked claims:
  * `TipSearch.changed`: the facts about a search survive changes of the stack.
  * `TipSearch.part`: a function that uses less of the stack can use the facts, too.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A function searches the entry `k` in the set with the header `h`. The pointer to the entry is
at `a`. The function uses the stack `S`. -/
structure TipSearch (p : Permissions) {ok : Word → Prop} (H : Heap ok) (S : Word × Nat) (h : Word)
    (t : Shape) (key : Word → Word) (R : Ranks) (k a : Word) (m : Memory) : Prop where
  /-- The set. -/
  nodes : NodesAt p H h t key m
  /-- The ranks of its entries. -/
  ranks : ∀ x ∈ t.list, RankAt p R (key x) m
  /-- The rank of the entry. -/
  rank : RankAt p R k m
  /-- The program may read the pointer. -/
  shown : Shown p.readable 8 (a, 8)
  /-- The pointer. -/
  value : readLE m a 8 = k
  /-- The stack is in use. -/
  taken : H.Owned m S.1 S.2
  /-- The set is not on the stack. -/
  gap : ∀ q ∈ setParts h t.list, Apart S q
  /-- The entries of the set are not on the stack. -/
  far : ∀ x ∈ t.list, Apart S (key x + 40#64, 104)
  /-- The entry is not on the stack. -/
  away : Apart S (k + 40#64, 104)
  /-- The pointer is not on the stack. -/
  clear : Apart S (a, 8)

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {S : Word × Nat} {h k a : Word}
  {t : Shape} {key : Word → Word} {R : Ranks} {m heap : Memory}

/-- An entry keeps its rank if only the stack changes. -/
theorem RankAt.changed {b : Word} (rank : RankAt p R b m) (step : Changes [S] m heap)
    (gap : Apart S (b + 40#64, 104)) : RankAt p R b heap := by
  refine rank.copied (changes_copy step ?_) (changes_copy step ?_)
  · simpa using gap.mono_right (.head (by decide))
  · simpa using gap.mono_right (by region)

/-- The facts survive changes of the stack. -/
theorem TipSearch.changed (s : TipSearch p H S h t key R k a m) (step : Changes [S] m heap) :
    TipSearch p H S h t key R k a heap := by
  have since : Since H [] [S] 0 m heap := .changes step (List.forall_mem_singleton.mpr s.taken)
  have value := s.value
  have here : Copy m heap a a 8 := changes_copy step (by simpa using s.clear)
  exact { s with
    nodes := s.nodes.since since (List.forall_mem_singleton.mpr s.gap)
    ranks := fun x mem => (s.ranks x mem).changed step (s.far x mem)
    rank := s.rank.changed step s.away
    value := by rv_fact
    taken := since.owned s.taken }

/-- The facts hold for a part of the stack. -/
theorem TipSearch.part {T : Word × Nat} (s : TipSearch p H S h t key R k a m) (part : Part T S) :
    TipSearch p H T h t key R k a m :=
  { s with
    taken := used_part s.taken part
    gap := fun q mem => (s.gap q mem).mono part
    far := fun x mem => (s.far x mem).mono part
    away := s.away.mono part
    clear := s.clear.mono part }

end BtcLean.Impl.ISA.RV64.Chain
