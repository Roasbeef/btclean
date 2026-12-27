import BtcLean.Impl.ISA.RV64.Chain.EntrySet.Grown
import BtcLean.Impl.ISA.RV64.Chain.Tips.TipCover
import BtcLean.Impl.ISA.RV64.Chain.Tips.TipPlace

/-!
  # A new candidate tip in the memory of Core on RV64

  The program requests a node, stores the entry in it, and calls a library function that links the
  node. Then it adds one to the number of nodes. The compiler repeats this code in each function
  that adds a candidate.

  Checked claims:
  * `tip_ready`: the state in front of the library function meets its conditions.
  * `tip_joined`: the set has the new entry after these steps.
  * `TipAdded.quiet`: the set keeps it while the program uses the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {h k y a b s : Word} {t t' : Shape}
  {key : Word → Word} {R : Ranks} {m heap out mid fin e : Memory} {xs ys : List Word}
  {S : List (Word × Nat)}

/-- The set with the entry `k`. -/
def TipAdded (p : Permissions) (H : Heap (Data p)) (h : Word) (t : Shape) (key : Word → Word)
    (R : Ranks) (k : Word) (S : List (Word × Nat)) (m fin : Memory) : Prop :=
  ∃ t' key', (k ∈ t.list.map key ∧ t' = t ∧ key' = key ∨
      k ∉ t.list.map key ∧ Extended H m t key k t' key') ∧
    NodesAt p H h t' key' fin ∧ (t'.list.Pairwise fun x y => R.Less (key' x) (key' y)) ∧
      readLE fin (h + 32#64) 8 = BitVec.ofNat 64 t'.list.length ∧ Since H [] S 1 m fin

/-- The new node `a` holds the entry `k`. The library function may link it. -/
theorem tip_ready (nodes : NodesAt p H h t key heap) (gap : ∀ q ∈ setParts h t.list,
      Apart (s, 4096) q) (taken : H.Owned heap s 4096)
    (grant : H.Grant [(s, 4096)] heap out 40 a) (stores : Changes [(a + 32#64, 8)] out mid)
    (spot : TipSpot R t h key k y b xs ys heap) :
    Movable p (s, 4096) (a :: h :: t.list) ∧ SetHeader mid h t ∧ Side t h y b xs ys mid := by
  have fresh := unused_grant grant
  have ownNode := granted_own grant
  have step : Since H [] [(s, 4096)] 1 heap out := .grant grant
  have away (q : Word × Nat) (mem : q ∈ setParts h t.list) : Apart (a, 40) q :=
    fresh.apart (nodes.used q mem)
  have slice : Part (a + 32#64, 8) (a, 40) := by region
  have copies (x : Word) (mem : x ∈ t.list) : Copy heap mid x x 40 :=
    copy_keep (step.copy (nodes.used _ (node_part mem)) (List.forall_mem_singleton.mpr
      (gap _ (node_part mem)))) stores (List.forall_mem_singleton.mpr
        ((away _ (node_part mem)).mono slice))
  have copy : Copy heap mid h h 40 :=
    copy_keep (step.copy nodes.taken (List.forall_mem_singleton.mpr (gap _ (.head _)))) stores
      (List.forall_mem_singleton.mpr ((away _ (.head _)).mono slice))
  obtain ⟨order, _, _, side⟩ := spot
  refine ⟨?_, nodes.tree.copied (copy_head (k := 32) copy (by decide)) fun x mem =>
    copy_head (copies x mem) (by decide), side_copied side order copies⟩
  refine movable_cons (nodes.movable gap) (by region)
    ((fresh.apart taken).symm.mono_right (.head (by decide))) fun b mem => ?_
  have mem : (b, 40) ∈ setParts h t.list := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · exact node_part mem
  exact ((away _ mem).mono (.head (by decide))).mono_right (.head (by decide))

/-- The header of the set keeps its number until the program adds one. -/
theorem tip_number (nodes : NodesAt p H h t key heap) (gap : ∀ q ∈ setParts h t.list,
      Apart (s, 4096) q) (grant : H.Grant [(s, 4096)] heap out 40 a)
    (stores : Changes [(a + 32#64, 8)] out mid)
    (linked : Changes ((s, 4096) :: (a :: h :: t.list).map links) mid fin) :
    Copy heap fin (h + 32#64) (h + 32#64) 8 := by
  have fresh := unused_grant grant
  have ownNode := granted_own grant
  have step : Since H [] [(s, 4096)] 1 heap out := .grant grant
  have away (q : Word × Nat) (mem : q ∈ setParts h t.list) : Apart (a, 40) q :=
    fresh.apart (nodes.used q mem)
  have slice : Part (a + 32#64, 8) (a, 40) := by region
  have rest : Part (h + 32#64, 8) (h, 40) := by region
  have copy : Copy heap mid h h 40 :=
    copy_keep (step.copy nodes.taken (List.forall_mem_singleton.mpr (gap _ (.head _)))) stores
      (List.forall_mem_singleton.mpr ((away _ (.head _)).mono slice))
  refine copy_keep (copy_slice (o := 32) copy (by decide)) linked fun q mem => ?_
  simp only [List.map_cons, List.mem_cons, List.mem_map] at mem
  rcases mem with rfl | rfl | rfl | ⟨x, mem, rfl⟩
  · exact (gap _ (.head _)).mono_right rest
  · exact ((away _ (.head _)).mono (.head (by decide))).mono_right rest
  · region
  · exact ((((List.pairwise_cons.mp nodes.apart).1 _ (List.mem_map_of_mem mem)).mono
      rest).mono_right (.head (by decide))).symm

/-- The set has the new entry `k`. -/
theorem tip_joined (first : Since H [] S 0 m heap) (nodes : NodesAt p H h t key heap)
    (gap : ∀ q ∈ setParts h t.list, Apart (s, 4096) q) (taken : H.Owned heap s 4096)
    (sorted : t.list.Pairwise fun x y => R.Less (key x) (key y))
    (spot : TipSpot R t h key k y b xs ys heap)
    (grant : H.Grant [(s, 4096)] heap out 40 a) (stores : Changes [(a + 32#64, 8)] out mid)
    (value : readLE mid (a + 32#64) 8 = k)
    (linked : Changes ((s, 4096) :: (a :: h :: t.list).map links) mid fin)
    (counted : Changes [(h + 32#64, 8)] fin e) (tree : SetHeader fin h t')
    (order' : t'.list = xs ++ a :: ys)
    (count : readLE e (h + 32#64) 8 = BitVec.ofNat 64 (t.list.length + 1))
    (inside : ∀ q ∈ (s, 4096) :: setParts h t.list, ∃ r ∈ S, Part q r) :
    TipAdded p H h t key R k S m e ∧ Since H [] ((s, 4096) :: setParts h t.list) 1 heap e := by
  obtain ⟨order, before, after, _⟩ := spot
  obtain ⟨joined, total, perm, other⟩ := nodes.grown order grant stores value linked counted tree
    order' taken gap
  refine ⟨⟨t', _, .inr ⟨fun mem => ?_, perm.since first⟩, joined, ?_, ?_, ?_⟩, total⟩
  · obtain ⟨x, mem, same⟩ := List.mem_map.mp mem
    rw [order] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact R.less_irrefl (same ▸ before x mem)
    · exact R.less_irrefl (same ▸ after x mem)
  · rw [order']
    exact sorted_grown (S := fun x y => R.Less x y) (order ▸ sorted) before after (order ▸ other)
  · rw [count, order', order]
    simp [Nat.add_assoc]
  · exact first.trans total (by simp) fun q mem => .inl (inside q mem)

/-- The set keeps the entry `k` while the program uses the part `W` of the stack `Q`. -/
theorem TipAdded.quiet {Q W : Word × Nat} (added : TipAdded p H h t key R k S m heap)
    (step : Changes [W] heap fin) (part : Part W Q) (taken : H.Owned m Q.1 Q.2)
    (gap : ∀ q ∈ setParts h t.list, Apart Q q) (inside : ∃ r ∈ S, Part Q r) :
    TipAdded p H h t key R k S m fin := by
  obtain ⟨t', key', answer, nodes, sorted, count, since⟩ := added
  have last : Since H [] [W] 0 heap fin := .changes step
    (List.forall_mem_singleton.mpr (since.owned (used_part taken part)))
  have clear (q : Word × Nat) (mem : q ∈ setParts h t'.list) : Apart Q q := by
    rcases answer with ⟨_, rfl, _⟩ | ⟨_, _, a, perm, fresh⟩
    · exact gap q mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact gap _ (.head _)
      · obtain ⟨x, one, rfl⟩ := List.mem_map.mp mem
        rcases List.mem_cons.mp (perm.mem_iff.mp one) with rfl | old
        · exact (fresh.apart taken).symm
        · exact gap _ (node_part old)
  have number : Copy heap fin (h + 32#64) (h + 32#64) 8 := changes_copy step
    (List.forall_mem_singleton.mpr (((clear _ (.head _)).mono part).mono_right
      (.at_ (s := (h, 40)) 32#64 8 (Nat.le_of_ble_eq_true rfl))))
  obtain ⟨r, mem, wide⟩ := inside
  exact ⟨t', key', answer, nodes.since last (List.forall_mem_singleton.mpr fun q mem =>
    (clear q mem).mono part), sorted, by rv_fact, since.trans last (by simp)
      (List.forall_mem_singleton.mpr (.inl ⟨r, mem, part.trans wide⟩))⟩

end BtcLean.Impl.ISA.RV64.Chain
