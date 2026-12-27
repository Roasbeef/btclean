import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary

/-!
  # A red-black tree for each list of nodes

  The contract of `_Rb_tree_insert_and_rebalance` promises a red-black tree with one more
  node. This is possible only if there is such a tree and if one can store it in the same nodes.

  Checked claims:
  * `exists_shape`: each list of nodes is the list of a red-black tree with a black root.
  * `exists_header`: one can store it in memory. Only the nodes and the header change.
  * `Planted.unique`: the memory holds only one tree.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {m heap : Memory} {t : Shape} {a q h x : Word}

/-- Each path has `k` black nodes. Only the last nodes are red. -/
private theorem exists_layers (k : Nat) : ∀ l : List Word, 2 ^ k ≤ l.length + 1 →
    l.length + 1 ≤ 2 ^ (k + 1) → ∃ t : Shape, t.list = l ∧ t.Balanced k ∧
      (0 < k → t.isRed = false) := by
  induction k with
  | zero =>
    intro l _ most
    match l, most with
    | [], _ => exact ⟨.leaf, rfl, rfl, fun _ => rfl⟩
    | [x], _ => exact ⟨.node true .leaf x .leaf, rfl, ⟨rfl, rfl, rfl, rfl⟩, by omega⟩
    | _ :: _ :: _, most =>
      simp only [List.length_cons] at most
      omega
  | succ k ih =>
    intro l least most
    rw [Nat.pow_succ] at least
    rw [Nat.pow_succ 2 (k + 1)] at most
    have some := Nat.pow_pos (n := k) (show 0 < 2 by decide)
    have lt : (l.length - 1) / 2 < l.length := by omega
    obtain ⟨one, oneList, oneBlack, _⟩ := ih (l.take ((l.length - 1) / 2))
      (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
    obtain ⟨two, twoList, twoBlack, _⟩ := ih (l.drop ((l.length - 1) / 2 + 1))
      (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
    refine ⟨.node false one l[(l.length - 1) / 2] two, ?_, ⟨k, rfl, oneBlack, twoBlack⟩,
      fun _ => rfl⟩
    rw [Shape.list, oneList, twoList, ← List.drop_eq_getElem_cons lt, List.take_append_drop]

/-- Each list of nodes has a red-black tree. -/
theorem exists_shape (l : List Word) :
    ∃ t : Shape, t.list = l ∧ (∃ n, t.Balanced n) ∧ t.isRed = false := by
  cases l with
  | nil => exact ⟨.leaf, rfl, ⟨0, rfl⟩, rfl⟩
  | cons x l =>
    have least := Nat.log2_self_le (n := (x :: l).length + 1) (by omega)
    have most := Nat.lt_log2_self (n := (x :: l).length + 1)
    obtain ⟨t, list, balanced, black⟩ := exists_layers _ (x :: l) least most.le
    refine ⟨t, list, ⟨_, balanced⟩, black ?_⟩
    rcases Nat.eq_zero_or_pos ((x :: l).length + 1).log2 with zero | pos
    · rw [zero, List.length_cons] at most
      omega
    · exact pos

/-- The memory with the 32 bytes of a node. -/
def node (m : Memory) (x color parent left right : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 4 m x color) (x + 8#64) parent) (x + 16#64) left)
    (x + 24#64) right

/-- Only these bytes change. -/
theorem node_changes (m : Memory) (x color parent left right : Word) :
    Changes [links x] m (node m x color parent left right) :=
  (((Changes.store (off := 0) (.head _) (by decide) (by simp) _ _).trans
    (Changes.store (off := 8) (.head _) (by decide) rfl _ _)).trans
      (Changes.store (off := 16) (.head _) (by decide) rfl _ _)).trans
        (Changes.store (off := 24) (.head _) (by decide) rfl _ _)

private theorem apart_fields {i j : Word} {w n : Nat}
    (far : ∀ k : Fin n, w ≤ (j + BitVec.ofNat 64 k.val - i).toNat) (m : Memory) (x v : Word) :
    readLE (storeLE w m (x + i) v) (x + j) n = readLE m (x + j) n :=
  DisjointRead.read_field m x i j v w n far

/-- The fields of the node. -/
theorem node_reads (m : Memory) (x color parent left right : Word) :
    readLE (node m x color parent left right) x 4 = (color.setWidth 32).setWidth 64 ∧
      readLE (node m x color parent left right) (x + 8#64) 8 = parent ∧
      readLE (node m x color parent left right) (x + 16#64) 8 = left ∧
      readLE (node m x color parent left right) (x + 24#64) 8 = right := by
  have start (heap : Memory) : readLE heap x 4 = readLE heap (x + 0#64) 4 := by
    rw [BitVec.add_zero]
  refine ⟨?_, ?_, ?_, read_eight _ _ _⟩
  · rw [node, start, apart_fields (by decide), apart_fields (by decide), apart_fields (by decide),
      ← start]
    exact read_four _ _ _
  · rw [node, apart_fields (by decide), apart_fields (by decide)]
    exact read_eight _ _ _
  · rw [node, apart_fields (by decide)]
    exact read_eight _ _ _

/-- The address of the first node. -/
def root : Shape → Word
  | .leaf => 0#64
  | .node _ _ x _ => x

/-- The memory with the nodes of the tree. `q` is the parent of the first one. -/
def plant (m : Memory) : Shape → Word → Memory
  | .leaf, _ => m
  | .node red l x r, q =>
    plant (plant (node m x (if red then 0#64 else 1#64) q (root l) (root r)) l x) r x

/-- Only the nodes change. -/
theorem plant_changes (m : Memory) (t : Shape) (q : Word) :
    Changes (t.list.map links) m (plant m t q) := by
  induction t generalizing m q with
  | leaf => exact .refl
  | node red l x r hl hr =>
    rw [Shape.list, List.map_append, List.map_cons]
    refine ((node_changes _ _ _ _ _ _).mono ?_).trans
      (((hl _ x).mono ?_).trans ((hr _ x).mono ?_)) <;> intro s mem
    · simp_all
    · exact List.mem_append_left _ mem
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ mem)

private theorem copy_away {l : List Word} (h : Changes (l.map links) m heap)
    (apart : ∀ y ∈ l, Apart (links y) (links x)) : Copy m heap x x 32 :=
  fun i lt => h.byte (n := 32) (fun r mem => by
    obtain ⟨y, own, rfl⟩ := List.mem_map.mp mem
    exact (apart y own).reads) lt

/-- The nodes form the tree. -/
theorem plant_planted (m : Memory) (t : Shape) (q : Word)
    (apart : t.list.Pairwise fun x y => Apart (links x) (links y)) (nonzero : ∀ x ∈ t.list, x ≠ 0) :
    Planted (plant m t q) t (root t) q := by
  induction t generalizing m q with
  | leaf => rfl
  | node red l x r hl hr =>
    rw [Shape.list] at apart nonzero
    obtain ⟨apartL, apartR, across⟩ := List.pairwise_append.mp apart
    obtain ⟨first, apartR⟩ := List.pairwise_cons.mp apartR
    have one := node_reads m x (if red then 0#64 else 1#64) q (root l) (root r)
    set m1 := node m x (if red then 0#64 else 1#64) q (root l) (root r)
    have left := hl m1 x apartL fun y mem => nonzero y (List.mem_append_left _ mem)
    have changesL := plant_changes m1 l x
    set m2 := plant m1 l x
    have right := hr m2 x apartR fun y mem =>
      nonzero y (List.mem_append_right _ (List.mem_cons_of_mem _ mem))
    have changesR := plant_changes m2 r x
    change Planted (plant m2 r x) _ _ _
    set m3 := plant m2 r x
    have copyL := copy_away changesL fun y mem => across y mem x (.head _)
    have copyR := copy_away changesR fun y mem => (first y mem).symm
    have here : Copy m1 m3 x x 32 := fun i lt => (copyR i lt).trans (copyL i lt)
    have left := left.copied (heap := m3) fun y mem =>
      copy_away changesR fun z own => (across y mem z (List.mem_cons_of_mem _ own)).symm
    obtain ⟨color, parent, goL, goR⟩ := one
    have r1 : readLE m3 x 4 = readLE m1 x 4 := by rv_fact
    have r2 : readLE m3 (x + 8#64) 8 = readLE m1 (x + 8#64) 8 := by rv_fact
    have r3 : readLE m3 (x + 16#64) 8 = readLE m1 (x + 16#64) 8 := by rv_fact
    have r4 : readLE m3 (x + 24#64) 8 = readLE m1 (x + 24#64) 8 := by rv_fact
    refine ⟨rfl, nonzero x (List.mem_append_right _ (.head _)), ?_, r2.trans parent, ?_, ?_⟩
    · rw [r1, color]
      cases red <;> rfl
    · rw [r3, goL]
      exact left
    · rw [r4, goR]
      exact right

/-- One can store a red-black tree with any list of nodes. -/
theorem exists_header (m : Memory) (h : Word) (l : List Word)
    (apart : (h :: l).Pairwise fun x y => Apart (links x) (links y)) (nonzero : ∀ x ∈ l, x ≠ 0) :
    ∃ heap t, Changes ((h :: l).map links) m heap ∧ SetHeader heap h t ∧ t.list = l := by
  obtain ⟨t, rfl, balanced, black⟩ := exists_shape l
  obtain ⟨away, apart⟩ := List.pairwise_cons.mp apart
  have one := node_reads m h 0#64 (root t) (t.list.headD h) (t.list.getLastD h)
  have first := node_changes m h 0#64 (root t) (t.list.headD h) (t.list.getLastD h)
  set m1 := node m h 0#64 (root t) (t.list.headD h) (t.list.getLastD h)
  have tree := plant_planted m1 t h apart nonzero
  have changes := plant_changes m1 t h
  set m2 := plant m1 t h
  have copy := copy_away changes fun y mem => (away y mem).symm
  obtain ⟨color, parent, goL, goR⟩ := one
  have r1 : readLE m2 h 4 = readLE m1 h 4 := by rv_fact
  have r2 : readLE m2 (h + 8#64) 8 = readLE m1 (h + 8#64) 8 := by rv_fact
  have r3 : readLE m2 (h + 16#64) 8 = readLE m1 (h + 16#64) 8 := by rv_fact
  have r4 : readLE m2 (h + 24#64) 8 = readLE m1 (h + 24#64) 8 := by rv_fact
  refine ⟨m2, t, ?_, ⟨r1.trans color, ?_, r3.trans goL, r4.trans goR, black, balanced⟩, rfl⟩
  · exact (first.mono fun s mem => by simp_all).trans
      (changes.mono fun s mem => List.mem_cons_of_mem _ mem)
  · rw [r2, parent]
    exact tree

/-- The memory holds only one tree at an address. -/
theorem Planted.unique {t' : Shape} (h : Planted m t a q)
    (k : Planted m t' a q) : t = t' := by
  induction t generalizing a q t' with
  | leaf =>
    cases h
    exact k.empty.symm
  | node red l x r hl hr =>
    obtain ⟨rfl, ne, color, _, left, right⟩ := h
    cases t' with
    | leaf => exact absurd k ne
    | node red' l' x' r' =>
      obtain ⟨rfl, _, color', _, left', right'⟩ := k
      obtain rfl := hl left left'
      obtain rfl := hr right right'
      have same := color.symm.trans color'
      cases red <;> cases red' <;> first | rfl | exact absurd same (by decide)

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
