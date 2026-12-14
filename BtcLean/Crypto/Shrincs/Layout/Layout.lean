import BtcLean.Crypto.Shrincs.Params
import Mathlib.Data.Nat.Bitwise
/-!
  # FXMSS layouts beyond the two the reference prescribes

  The FXMSS verifier recomputes a root from one WOTS+C leaf, the leaf's
  position (`leaf_height`, `leaf_index`) and an authentication path. It never
  learns where the other leaves are, so a signer may place its leaves in any
  binary tree. The reference prescribes two layouts, a balanced tree (BXMSS)
  and a left-leaning unbalanced one (UXMSS), and its key generation and
  signing know only those two.

  btcd's `shrincs` package (`tree.go`) adds a third constructor, `Join`,
  whose root has two layouts as its subtrees. `Layout` transcribes btcd's
  `Tree`: `unbalanced d` is `Unbalanced(d)`, `balanced d` is `Balanced(d)`,
  and `join l r` is `Join(l, r)`. The functions here are btcd's:

  - `depth`, `last`: the distance to the deepest leaf, and the number of
    leaves minus one (btcd's `depth` and `last` fields).
  - `valid`: what btcd's constructors accept. `Balanced` refuses a depth
    above `BXMSS_MAX_DEPTH`; `Join` refuses a result deeper than
    `FXMSS_HEIGHT - 1`, a right subtree at least `FXMSS_INDEX_BITS` deep,
    more than `2 ^ 64` leaves, and an encoding over 4,096 bytes. A depth
    byte limits `unbalanced` to 255.
  - `leafAt`: the leaf a state counter selects (btcd's `leafAt`). A join
    hands out its left subtree's leaves first, in that subtree's order, and
    then its right subtree's. An unbalanced tree hands out its right-hand
    leaves from the root down and then its bottom-left leaf.
  - `serialize`: btcd's encoding, a kind byte (0, 1 or 2) followed by a depth
    byte or by the encodings of the two subtrees. For a prescribed layout it
    is the reference's two-byte FXMSS structure.
  - `shape`: the flag byte btcd puts in the structure of a key: the kind for
    a prescribed layout and `0xff` (`ShapeCustom`) for a joined one.
  - `children`: the two subtrees below the root (btcd's `children`).

  `sub` is not btcd's: it names the subtree rooted at a position, built from
  the root down one level at a time, and is what the proofs in
  `Layout/Sign` and `Layout/Correct` walk.

  Checked claims:
  - `children_depth_lt`: below a root of positive depth, both subtrees are
    shallower.
  - `sub_add`: the subtree at depth `D + E` is the subtree, at depth `E`, of
    the subtree at depth `D` above it.
  - `leafAt_spec`: for a valid layout and a counter up to `last`, the leaf
    selected is at a depth `E` no deeper than the layout, its index is below
    `2 ^ E` and below `2 ^ 64`, the subtree at its position is a single
    leaf, and every ancestor of it is an internal node. This is what makes
    the leaf one the authentication path can reach.
  - `parse_serialize`, `valid_depth_le`: btcd's `ParseTree` reads back
    every valid layout's encoding, and a valid layout is at most 255 deep.
-/

namespace BtcLean.Shrincs

/-- The layout of an FXMSS tree: btcd's `Tree`. -/
inductive Layout where
  /-- `Unbalanced(depth)`: the reference's left-leaning tree, whose right
  children are all leaves; `depth + 1` leaves. -/
  | unbalanced (depth : Nat)
  /-- `Balanced(depth)`: the reference's complete tree; `2 ^ depth` leaves. -/
  | balanced (depth : Nat)
  /-- `Join(left, right)`: a root whose two subtrees are layouts. -/
  | join (left right : Layout)
  deriving DecidableEq, Repr

namespace Layout

/-- The distance from the root to the deepest leaf. -/
def depth : Layout → Nat
  | unbalanced d => d
  | balanced d => d
  | join l r => max l.depth r.depth + 1

/-- The number of leaves minus one. -/
def last : Layout → Nat
  | unbalanced d => d
  | balanced d => 2 ^ d - 1
  | join l r => l.last + r.last + 1

/-- btcd's encoding of a layout: `0 ‖ depth`, `1 ‖ depth`, or `2` followed by
the encodings of the two subtrees. -/
def serialize : Layout → List UInt8
  | unbalanced d => [0, UInt8.ofNat d]
  | balanced d => [1, UInt8.ofNat d]
  | join l r => 2 :: (l.serialize ++ r.serialize)

/-- The structure flag of a key with this layout: 0 (`ShapeUnbalanced`), 1
(`ShapeBalanced`) or 255 (`ShapeCustom`). -/
def shape : Layout → Nat
  | unbalanced _ => fxmssShapeUnbalanced
  | balanced _ => fxmssShapeBalanced
  | join _ _ => 255

/-- Whether btcd's constructors accept the layout. -/
def valid : Layout → Bool
  | unbalanced d => decide (d < 256)
  | balanced d => decide (d ≤ bxmssMaxDepth)
  | join l r =>
    l.valid && r.valid && decide (max l.depth r.depth < fxmssHeight) &&
      decide (r.depth < fxmssIndexBits) && decide (l.last + r.last + 1 < 2 ^ 64) &&
      decide ((join l r).serialize.length ≤ 4096)

/-- The two subtrees below the root, for a layout of positive depth. -/
def children : Layout → Layout × Layout
  | unbalanced d => (unbalanced (d - 1), unbalanced 0)
  | balanced d => (balanced (d - 1), balanced (d - 1))
  | join l r => (l, r)

/-- `leafAt`: the position `(index, depth)` of the leaf that counter `ctr`
selects, for a layout whose root is at `(index, depth)` of the whole tree. -/
def leafAt : Layout → (ctr index depth : Nat) → Nat × Nat
  | unbalanced d, ctr, index, depth =>
    if ctr = d then (index * 2 ^ d, depth + d)
    else (index * 2 ^ (ctr + 1) + 1, depth + ctr + 1)
  | balanced d, ctr, index, depth => (index * 2 ^ d + ctr, depth + d)
  | join l r, ctr, index, depth =>
    if ctr ≤ l.last then l.leafAt ctr (2 * index) (depth + 1)
    else r.leafAt (ctr - l.last - 1) (2 * index + 1) (depth + 1)

/-- `Tree.Leaf`: the leaf that counter `ctr` selects as `(index, depth)`, or
`none` when the layout has no stateful leaf (depth 0) or `ctr` is past the
last leaf. -/
def leaf (t : Layout) (ctr : Nat) : Option (Nat × Nat) :=
  if t.depth = 0 ∨ t.last < ctr then none else some (t.leafAt ctr 0 0)

/-- The subtree rooted at `(index, depth)`, relative to the root: the root at
depth 0, and below it the left or right subtree of the parent as the low bit
of the index says. Below a leaf it is meaningless. -/
def sub (t : Layout) : (depth index : Nat) → Layout
  | 0, _ => t
  | d + 1, i => if i % 2 = 0 then (t.sub d (i / 2)).children.1 else (t.sub d (i / 2)).children.2

/-- Below a root of positive depth, both subtrees are shallower. -/
theorem children_depth_lt (t : Layout) (h : t.depth ≠ 0) :
    t.children.1.depth < t.depth ∧ t.children.2.depth < t.depth := by
  cases t <;> simp_all [children, depth] <;> omega

/-- The subtree at depth `D + E` is the subtree, at depth `E`, of the subtree at
depth `D` above it. -/
theorem sub_add (t : Layout) (D E j : Nat) :
    t.sub (D + E) j = (t.sub D (j >>> E)).sub E (j % 2 ^ E) := by
  induction E generalizing j with
  | zero => simp [sub]
  | succ E ih =>
    rw [← Nat.add_assoc, sub, sub, ih]
    have h1 : (j / 2) >>> E = j >>> (E + 1) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        Nat.pow_succ, Nat.mul_comm]
    have h2 : j / 2 % 2 ^ E = j % 2 ^ (E + 1) / 2 := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    have h3 : j % 2 ^ (E + 1) % 2 = j % 2 := by
      rw [Nat.pow_succ, Nat.mod_mul_left_mod]
    rw [h1, h2, h3]

/-- Every subtree of a balanced tree, down to its depth, is balanced. -/
theorem sub_balanced (d D j : Nat) (h : D ≤ d) : (balanced d).sub D j = balanced (d - D) := by
  induction D generalizing j with
  | zero => rfl
  | succ D ih =>
    rw [sub, ih _ (by omega)]
    split <;> simp [children] <;> omega

/-- Down the left edge, every subtree of an unbalanced tree is unbalanced. -/
theorem sub_unbalanced_zero (d D : Nat) (h : D ≤ d) :
    (unbalanced d).sub D 0 = unbalanced (d - D) := by
  induction D with
  | zero => rfl
  | succ D ih =>
    rw [sub, ih (by omega)]
    simp [children]; omega

/-- A position is a leaf of `t` at depth `E` and index `j`: the subtree there is
a single leaf and every ancestor is an internal node. -/
def IsLeaf (t : Layout) (E j : Nat) : Prop :=
  (t.sub E j).depth = 0 ∧ ∀ D < E, (t.sub D (j >>> (E - D))).depth ≠ 0

/-- A leaf of the left subtree, under a join, is a leaf one level deeper. -/
theorem isLeaf_join_left {l r : Layout} {E j : Nat} (hj : j < 2 ^ E) (h : l.IsLeaf E j) :
    (join l r).IsLeaf (E + 1) j := by
  have key : ∀ D ≤ E, (join l r).sub (1 + D) (j >>> (E - D)) = l.sub D (j >>> (E - D)) := by
    intro D hD
    rw [sub_add]
    have h0 : j >>> (E - D) >>> D = 0 := by
      rw [← Nat.shiftRight_add, show E - D + D = E by omega, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt hj]
    have hlt : j >>> (E - D) < 2 ^ D := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
        show D + (E - D) = E by omega]
      exact hj
    rw [h0, Nat.mod_eq_of_lt hlt]
    simp [sub, children]
  refine ⟨?_, ?_⟩
  · have := key E le_rfl
    simp only [Nat.sub_self, Nat.shiftRight_zero] at this
    rw [show E + 1 = 1 + E by omega, this]
    exact h.1
  · intro D hD
    rcases D with _ | D
    · simp [sub, depth]
    · rw [show E + 1 - (D + 1) = E - D by omega, show D + 1 = 1 + D by omega, key D (by omega)]
      exact h.2 D (by omega)

/-- A leaf of the right subtree, under a join, is a leaf one level deeper whose
index gains a leading one bit. -/
theorem isLeaf_join_right {l r : Layout} {E j : Nat} (hj : j < 2 ^ E) (h : r.IsLeaf E j) :
    (join l r).IsLeaf (E + 1) (2 ^ E + j) := by
  have key : ∀ D ≤ E,
      (join l r).sub (1 + D) ((2 ^ E + j) >>> (E - D)) = r.sub D (j >>> (E - D)) := by
    intro D hD
    rw [sub_add]
    have hsplit : (2 ^ E + j) >>> (E - D) = 2 ^ D + j >>> (E - D) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        show 2 ^ E = 2 ^ D * 2 ^ (E - D) by rw [← Nat.pow_add]; congr 1; omega,
        Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_comm]
    have hlt : j >>> (E - D) < 2 ^ D := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
        show D + (E - D) = E by omega]
      exact hj
    have h1 : (2 ^ D + j >>> (E - D)) >>> D = 1 := by
      rw [Nat.shiftRight_eq_div_pow, show 2 ^ D + j >>> (E - D) = j >>> (E - D) + 2 ^ D * 1 by
        ring, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt]
    have h2 : (2 ^ D + j >>> (E - D)) % 2 ^ D = j >>> (E - D) := by
      rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
    rw [hsplit, h1, h2]
    simp [sub, children]
  refine ⟨?_, ?_⟩
  · have := key E le_rfl
    simp only [Nat.sub_self, Nat.shiftRight_zero] at this
    rw [show E + 1 = 1 + E by omega, this]
    exact h.1
  · intro D hD
    rcases D with _ | D
    · simp [sub, depth]
    · rw [show E + 1 - (D + 1) = E - D by omega, show D + 1 = 1 + D by omega, key D (by omega)]
      exact h.2 D (by omega)

/-- **The leaf a counter selects is a leaf of the layout.** For a valid layout
whose root is at `(index, depth)` and a counter up to `last`, `leafAt` gives
the position `(index * 2 ^ E + j, depth + E)`, where `E` is at most the
layout's depth and positive when that is, `j < 2 ^ E` and `j < 2 ^ 64`, and
`(E, j)` is a leaf of the layout. -/
theorem leafAt_spec (t : Layout) (hv : t.valid = true) (ctr i0 d0 : Nat)
    (hctr : ctr ≤ t.last) :
    ∃ E j, t.leafAt ctr i0 d0 = (i0 * 2 ^ E + j, d0 + E) ∧ E ≤ t.depth ∧
      (t.depth ≠ 0 → 1 ≤ E) ∧ j < 2 ^ E ∧ j < 2 ^ 64 ∧ t.IsLeaf E j := by
  induction t generalizing ctr i0 d0 with
  | balanced d =>
    replace hv : d ≤ 64 := by simp only [valid, bxmssMaxDepth] at hv; exact of_decide_eq_true hv
    simp only [last] at hctr
    have hpos := Nat.two_pow_pos d
    have hj : ctr < 2 ^ d := by omega
    refine ⟨d, ctr, rfl, le_rfl, fun h => by simp [depth] at h; omega, hj,
      lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) hv), ?_, ?_⟩
    · rw [sub_balanced d d ctr le_rfl]; simp [depth]
    · intro D hD
      rw [sub_balanced d D _ (by omega)]; simp [depth]; omega
  | unbalanced d =>
    simp only [last] at hctr
    by_cases hc : ctr = d
    · subst hc
      refine ⟨ctr, 0, by simp [leafAt], le_rfl, fun h => by simp [depth] at h; omega,
        Nat.two_pow_pos _, by norm_num, ?_, ?_⟩
      · rw [sub_unbalanced_zero ctr ctr le_rfl]; simp [depth]
      · intro D hD
        simp only [Nat.zero_shiftRight]
        rw [sub_unbalanced_zero ctr D (by omega)]; simp [depth]; omega
    · refine ⟨ctr + 1, 1, by simp [leafAt, hc]; omega, by simp [depth]; omega, fun _ => by omega,
        Nat.one_lt_two_pow (by omega), by norm_num, ?_, ?_⟩
      · rw [sub]
        simp only [show 1 % 2 = 1 from rfl, show 1 / 2 = 0 from rfl, Nat.one_ne_zero,
          ↓reduceIte, sub_unbalanced_zero d ctr (by omega)]
        simp [children, depth]
      · intro D hD
        rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega)),
          sub_unbalanced_zero d D (by omega)]
        simp [depth]; omega
  | join l r ihl ihr =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨⟨hl, hr⟩, hmax⟩, hrd⟩, hlast⟩, -⟩ := hv
    simp only [last] at hctr
    by_cases hc : ctr ≤ l.last
    · obtain ⟨E, j, heq, hE, -, hj, hj64, hleaf⟩ := ihl hl ctr (2 * i0) (d0 + 1) hc
      refine ⟨E + 1, j, ?_, by simp [Layout.depth]; omega, fun _ => by omega,
        lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) (by omega)), hj64,
        isLeaf_join_left hj hleaf⟩
      simp only [leafAt, hc, ↓reduceIte, heq, Prod.mk.injEq]
      constructor
      · rw [Nat.pow_succ]; ring
      · omega
    · obtain ⟨E, j, heq, hE, -, hj, -, hleaf⟩ :=
        ihr hr (ctr - l.last - 1) (2 * i0 + 1) (d0 + 1) (by omega)
      have hE64 : E < 64 := by simp only [fxmssIndexBits] at hrd; omega
      have hlt : 2 ^ E + j < 2 ^ (E + 1) := by rw [Nat.pow_succ]; omega
      refine ⟨E + 1, 2 ^ E + j, ?_, by simp [Layout.depth]; omega, fun _ => by omega, hlt,
        lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)),
        isLeaf_join_right hj hleaf⟩
      simp only [leafAt, hc, ↓reduceIte, heq, Prod.mk.injEq]
      constructor
      · rw [Nat.pow_succ]; ring
      · omega

/-- btcd's `parseTree`: one layout from the front of the bytes, and the bytes
after it. `fuel` bounds the recursion; the encoding's length is enough. -/
def parsePrefix : (fuel : Nat) → List UInt8 → Option (Layout × List UInt8)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, b :: rest =>
    if b = 0 then
      match rest with
      | d :: rest => some (unbalanced d.toNat, rest)
      | [] => none
    else if b = 1 then
      match rest with
      | d :: rest => some (balanced d.toNat, rest)
      | [] => none
    else if b = 2 then do
      let (l, rest) ← parsePrefix fuel rest
      let (r, rest) ← parsePrefix fuel rest
      pure (join l r, rest)
    else none

/-- btcd's `ParseTree`: the layout an encoding describes, or `none` for an
encoding with trailing bytes or one that describes no valid layout. -/
def parse (b : List UInt8) : Option Layout :=
  match parsePrefix b.length b with
  | some (t, []) => if t.valid then some t else none
  | _ => none

/-- Every depth byte of a valid layout fits in a byte. -/
def DepthsFit : Layout → Prop
  | unbalanced d => d < 256
  | balanced d => d < 256
  | join l r => l.DepthsFit ∧ r.DepthsFit

/-- A valid layout's depth bytes fit in a byte. -/
theorem depthsFit_of_valid {t : Layout} (hv : t.valid = true) : t.DepthsFit := by
  induction t with
  | unbalanced d => simpa [valid, DepthsFit] using hv
  | balanced d =>
    simp only [valid] at hv
    have := of_decide_eq_true hv
    simp only [DepthsFit, bxmssMaxDepth] at this ⊢; omega
  | join l r ihl ihr =>
    simp only [valid, Bool.and_eq_true] at hv
    exact ⟨ihl hv.1.1.1.1.1, ihr hv.1.1.1.1.2⟩

/-- With enough fuel, parsing an encoding gives back the layout and the bytes
after it. -/
theorem parsePrefix_serialize (t : Layout) (ht : t.DepthsFit) (fuel : Nat)
    (hfuel : t.serialize.length ≤ fuel) (rest : List UInt8) :
    parsePrefix fuel (t.serialize ++ rest) = some (t, rest) := by
  induction t generalizing fuel rest with
  | unbalanced d =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [serialize] at hfuel; omega⟩
    simp only [DepthsFit] at ht
    simp [serialize, parsePrefix, UInt8.toNat_ofNat', Nat.mod_eq_of_lt ht]
  | balanced d =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [serialize] at hfuel; omega⟩
    simp only [DepthsFit] at ht
    simp [serialize, parsePrefix, UInt8.toNat_ofNat', Nat.mod_eq_of_lt ht]
  | join l r ihl ihr =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [serialize] at hfuel; omega⟩
    simp only [serialize, List.length_cons, List.length_append] at hfuel
    simp only [serialize, List.cons_append, List.append_assoc, parsePrefix]
    simp only [show (2 : UInt8) ≠ 0 by decide, show (2 : UInt8) ≠ 1 by decide, ↓reduceIte]
    rw [ihl ht.1 f (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ihr ht.2 f (by omega)]
    rfl

/-- **Parsing inverts encoding.** btcd's `ParseTree` of a valid layout's
encoding is the layout. -/
theorem parse_serialize {t : Layout} (hv : t.valid = true) : parse t.serialize = some t := by
  unfold parse
  have := parsePrefix_serialize t (depthsFit_of_valid hv) t.serialize.length le_rfl []
  rw [List.append_nil] at this
  rw [this]
  simp [hv]

/-- A valid layout is at most 255 levels deep. -/
theorem valid_depth_le {t : Layout} (hv : t.valid = true) : t.depth ≤ fxmssHeight := by
  cases t with
  | join l r =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [depth, fxmssHeight] at hv ⊢; omega
  | balanced d =>
    simp only [valid] at hv
    have := of_decide_eq_true hv
    simp only [depth, fxmssHeight, bxmssMaxDepth] at this ⊢; omega
  | unbalanced d =>
    simp only [valid] at hv
    have := of_decide_eq_true hv
    simp only [depth, fxmssHeight] at this ⊢; omega

end Layout

end BtcLean.Shrincs
