import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
  # Lists of nodes in memory

  The hash table of the C++ library keeps its nodes in one list. The first word
  of a node is the address of the next node. The table has a word of its own that
  leads to the first node.

  Checked claims:
  * `Chained.next`: the pointers around a node in the middle of the list.
  * `Chained.copied`: the list survives changes elsewhere.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The nodes `ks` form the list that starts with the pointer at `l`. -/
def Chained (m : Memory) : Word → List Word → Prop
  | l, [] => readLE m l 8 = 0#64
  | l, a :: rest => readLE m l 8 = a ∧ Chained m a rest

variable {m heap : Memory} {l y : Word} {ks xs ys : List Word}


/-- The pointer in front of a node and the pointer of the node. -/
theorem Chained.next (list : Chained m l ks) (order : ks = xs ++ y :: ys) :
    readLE m (xs.getLastD l) 8 = y ∧ readLE m y 8 = ys.headD 0#64 := by
  subst order
  induction xs generalizing l with
  | nil =>
    refine ⟨list.1, ?_⟩
    cases ys with
    | nil => exact list.2
    | cons z ys => exact list.2.1
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := list
    rw [List.getLastD_cons]
    exact ih rest

/-- The list survives if the pointers do. -/
theorem Chained.copied (list : Chained m l ks) (first : Copy m heap l l 8)
    (copy : ∀ x ∈ ks, Copy m heap x x 8) : Chained heap l ks := by
  induction ks generalizing l with
  | nil => exact (read_copied first).trans list
  | cons x ks ih =>
    exact ⟨(read_copied first).trans list.1, ih list.2 (copy x (.head _)) fun y mem =>
      copy y (.tail _ mem)⟩

end BtcLean.Impl.ISA.RV64.Chain
