import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
  # Red-black trees in memory

  The set of the C++ library is a red-black tree. A node starts with 32 bytes:
  the color, the parent, the left child and the right child. The object holds a
  node without a value, the header. It points to the root and to the first and
  the last node.

  Checked claims:
  * `Shape.height_le`: the height is at most twice the logarithm of the number
    of nodes. The function that deletes the nodes needs this for its stack.
  * `Planted.copied`, `SetHeader.copied`: a tree survives changes elsewhere.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A tree of nodes. -/
inductive Shape where
  /-- No node. -/
  | leaf
  /-- The color, the left subtree, the address of the node and the right subtree. -/
  | node (red : Bool) (left : Shape) (at_ : Word) (right : Shape)

namespace Shape

/-- The addresses of the nodes in the order of the set. -/
def list : Shape → List Word
  | leaf => []
  | node _ l a r => l.list ++ a :: r.list

/-- The number of nodes on the longest path. -/
def height : Shape → Nat
  | leaf => 0
  | node _ l _ r => max l.height r.height + 1

/-- The color of the first node. -/
def isRed : Shape → Bool
  | leaf => false
  | node red _ _ _ => red

/-- Each path has `n` black nodes and no red node has a red child. -/
def Balanced : Shape → Nat → Prop
  | leaf, n => n = 0
  | node true l _ r, n => l.Balanced n ∧ r.Balanced n ∧ l.isRed = false ∧ r.isRed = false
  | node false l _ r, n => ∃ k, n = k + 1 ∧ l.Balanced k ∧ r.Balanced k

/-- A path is at most twice as long as its number of black nodes. -/
theorem Balanced.height_le {t : Shape} {n : Nat} (h : t.Balanced n) :
    t.height ≤ 2 * n + t.isRed.toNat := by
  induction t generalizing n with
  | leaf => exact Nat.zero_le _
  | node red l a r hl hr =>
    cases red with
    | true =>
      obtain ⟨one, two, left, right⟩ := h
      have one := hl one
      have two := hr two
      simp only [left, right, Bool.toNat_false] at one two
      simp only [height, isRed, Bool.toNat_true]
      omega
    | false =>
      obtain ⟨k, rfl, one, two⟩ := h
      have one := hl one
      have two := hr two
      have a := l.isRed.toNat_le
      have b := r.isRed.toNat_le
      simp only [height, isRed, Bool.toNat_false]
      omega

/-- There are enough nodes for the black ones. -/
theorem Balanced.length_ge {t : Shape} {n : Nat} (h : t.Balanced n) :
    2 ^ n ≤ t.list.length + 1 := by
  induction t generalizing n with
  | leaf =>
    subst h
    exact Nat.le_refl 1
  | node red l a r hl hr =>
    simp only [list, List.length_append, List.length_cons]
    cases red with
    | true =>
      have one := hl h.1
      omega
    | false =>
      obtain ⟨k, rfl, one, two⟩ := h
      have one := hl one
      have two := hr two
      rw [Nat.pow_succ]
      omega

/-- The bound for the height. -/
theorem height_le {t : Shape} {n k : Nat} (h : t.Balanced n) (black : t.isRed = false)
    (small : t.list.length + 1 < 2 ^ (k + 1)) : t.height ≤ 2 * k := by
  have one := h.height_le
  have two := h.length_ge
  have : n < k + 1 := (Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_of_le_of_lt two small)
  rw [black, Bool.toNat_false] at one
  omega

end Shape

/-- The nodes of the tree `t` are in memory. The first one is at `a` and its parent
at `q`. -/
def Planted (m : Memory) : Shape → Word → Word → Prop
  | .leaf, a, _ => a = 0#64
  | .node red l x r, a, q => a = x ∧ x ≠ 0#64 ∧ readLE m x 4 = (if red then 0#64 else 1#64) ∧
      readLE m (x + 8#64) 8 = q ∧ Planted m l (readLE m (x + 16#64) 8) x ∧
      Planted m r (readLE m (x + 24#64) 8) x

/-- The header at `h` belongs to the tree `t`. -/
structure SetHeader (m : Memory) (h : Word) (t : Shape) : Prop where
  /-- The header is red. -/
  color : readLE m h 4 = 0#64
  /-- The nodes. -/
  tree : Planted m t (readLE m (h + 8#64) 8) h
  /-- The first node. -/
  first : readLE m (h + 16#64) 8 = t.list.headD h
  /-- The last node. -/
  last : readLE m (h + 24#64) 8 = t.list.getLastD h
  /-- The root is black. -/
  black : t.isRed = false
  /-- The tree is a red-black tree. -/
  balanced : ∃ n, t.Balanced n

variable {m heap : Memory} {t : Shape} {a q h : Word}

/-- A tree at the null address has no nodes. -/
theorem Planted.empty (h : Planted m t 0#64 q) : t = .leaf := by
  cases t with
  | leaf => rfl
  | node => exact absurd h.1.symm h.2.1

/-- No node is at address zero. -/
theorem Planted.nonzero (tree : Planted m t a q) : ∀ x ∈ t.list, x ≠ 0#64 := by
  induction t generalizing a q with
  | leaf => simp [Shape.list]
  | node red l x r hl hr =>
    obtain ⟨_, ne, _, _, left, right⟩ := tree
    intro y mem
    simp only [Shape.list, List.mem_append, List.mem_cons] at mem
    rcases mem with mem | rfl | mem
    · exact hl left y mem
    · exact ne
    · exact hr right y mem

/-- Nodes that keep their bytes still form the tree. -/
theorem Planted.copied (tree : Planted m t a q) (copy : ∀ x ∈ t.list, Copy m heap x x 32) :
    Planted heap t a q := by
  induction t generalizing a q with
  | leaf => exact tree
  | node red l x r hl hr =>
    obtain ⟨rfl, ne, color, parent, left, right⟩ := tree
    have here := copy a (by simp [Shape.list])
    have l1 : readLE heap (a + 16#64) 8 = readLE m (a + 16#64) 8 := by rv_fact
    have r1 : readLE heap (a + 24#64) 8 = readLE m (a + 24#64) 8 := by rv_fact
    refine ⟨rfl, ne, by rv_fact, by rv_fact, ?_, ?_⟩
    · rw [l1]
      exact hl left fun x mem => copy x (by simp [Shape.list, mem])
    · rw [r1]
      exact hr right fun x mem => copy x (by simp [Shape.list, mem])

/-- And the header keeps its bytes too. -/
theorem SetHeader.copied (tree : SetHeader m h t) (header : Copy m heap h h 32)
    (copy : ∀ x ∈ t.list, Copy m heap x x 32) : SetHeader heap h t := by
  obtain ⟨color, tree, first, last, black, balanced⟩ := tree
  refine ⟨by rv_fact, ?_, by rv_fact, by rv_fact, black, balanced⟩
  rw [show readLE heap (h + 8#64) 8 = readLE m (h + 8#64) 8 by rv_fact]
  exact tree.copied copy

end BtcLean.Impl.ISA.RV64.Chain
