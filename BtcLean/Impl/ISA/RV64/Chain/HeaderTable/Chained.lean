import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
  # Lists of nodes in memory

  The hash table of the C++ library keeps its nodes in one list. The first word
  of a node is the address of the next node. The table has a word of its own that
  leads to the first node.

  Checked claims:
  * `Chained.next`: the pointers around a node in the middle of the list.
  * `Chained.copied`: the list survives changes elsewhere.
  * `Chained.insert`: a new node between two others.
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

/-- The list depends only on the pointers. -/
theorem Chained.same (list : Chained m l ks)
    (keep : ∀ x ∈ l :: ks, readLE heap x 8 = readLE m x 8) : Chained heap l ks := by
  induction ks generalizing l with
  | nil => exact (keep l (.head _)).trans list
  | cons x ks ih => exact ⟨(keep l (.head _)).trans list.1, ih list.2 fun y mem =>
      keep y (.tail _ mem)⟩

/-- The list survives if the pointers do. -/
theorem Chained.copied (list : Chained m l ks) (first : Copy m heap l l 8)
    (copy : ∀ x ∈ ks, Copy m heap x x 8) : Chained heap l ks :=
  list.same fun x mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact read_copied first
    · exact read_copied (copy x mem)

/-- A new node `x` behind the nodes `xs`. -/
theorem Chained.insert {x : Word} (list : Chained m l (xs ++ ys)) (nodup : (l :: (xs ++ ys)).Nodup)
    (link : readLE heap x 8 = readLE m (xs.getLastD l) 8) (here : readLE heap (xs.getLastD l) 8 = x)
    (keep : ∀ y ∈ l :: (xs ++ ys), y ≠ xs.getLastD l → readLE heap y 8 = readLE m y 8) :
    Chained heap l (xs ++ x :: ys) := by
  induction xs generalizing l with
  | nil =>
    refine ⟨here, ?_⟩
    rw [List.getLastD_nil] at link keep
    rw [List.nil_append] at list nodup keep
    cases ys with
    | nil => exact link.trans list
    | cons y ys =>
      refine ⟨link.trans list.1, list.2.same fun z mem => keep z (.tail _ mem) fun eq => ?_⟩
      exact (List.nodup_cons.mp nodup).1 (eq ▸ mem)
  | cons z xs ih =>
    rw [List.getLastD_cons] at link here keep
    have ne : l ≠ xs.getLastD z := fun eq => by
      refine (List.nodup_cons.mp nodup).1 ?_
      rw [eq]
      rcases List.eq_nil_or_concat xs with rfl | ⟨zs, w, rfl⟩ <;> simp
    exact ⟨(keep l (.head _) ne).trans list.1, ih list.2 (List.nodup_cons.mp nodup).2 link here
      fun y mem => keep y (.tail _ mem)⟩

end BtcLean.Impl.ISA.RV64.Chain
