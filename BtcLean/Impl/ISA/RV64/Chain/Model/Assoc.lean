import BtcLean.Impl.ISA.RV64.Chain.Go.SetView
import BtcLean.Impl.ISA.RV64.Chain.Model.Links

/-!
  # Maps with keys of bytes in the simple program

  The runtime stores a map in a hash table. The simple library uses a linked
  list. The header of the map is one word, which points to the newest node. A
  node has the value, the pointer to the next node, a mark of removal and the
  key. A new value of a key goes into a new node in front of the older ones.

  Checked claims:
  * `assoc_key`: the memory determines the contents of a map.
  * `assoc_empty`: a header of zero is the empty map.
  * `assoc_push`: one more node sets the value of a key.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The node of the newest value of the key, unless it was removed. -/
def nodeAt (m : Memory) (k : Nat) : List Word → List (BitVec 8) → Option Word
  | [], _ => none
  | x :: l, key =>
    if readLE m (x + 16#64) 8 = 0#64 ∧ keyAt m (x + 24#64) k = key then some x
    else nodeAt m k l key

/-- The value of the key. -/
def valueAt (m : Memory) (k : Nat) (l : List Word) (key : List (BitVec 8)) : Option Word :=
  (nodeAt m k l key).map fun x => readLE m x 8

/-- The list from `a` on has nodes at these addresses. All of them satisfy `ok`. -/
def Chained (m : Memory) (ok : Word → Prop) : Word → List Word → Prop
  | a, [] => a = 0#64
  | a, x :: rest => a = x ∧ x ≠ 0#64 ∧ ok x ∧ Chained m ok (readLE m (x + 8#64) 8) rest

/-- A node with a key of `k` bytes at `x` lies in the ranges `ms` and does not meet the
header at `p`. The value has a range of its own, because the caller writes it. -/
structure Node (ms : List (Word × Nat)) (p : Word) (k : Nat) (x : Word) : Prop where
  /-- It is aligned. -/
  shown : Shown access.readable 8 (x, 24 + k)
  /-- The value. -/
  value : ∃ s ∈ ms, Part (x, 8) s
  /-- The pointer, the mark and the key. -/
  rest : ∃ s ∈ ms, Part (x + 8#64, 16 + k) s
  /-- It does not meet the header. -/
  off : Apart (p, 8) (x, 24 + k)

/-- The map at `p` gives `f` and has at most `n` nodes. -/
def assoc (k : Nat) (m : Memory) (p : Word) (ms : List (Word × Nat))
    (f : List (BitVec 8) → Option Word) (n : Nat) : Prop :=
  (∃ s ∈ ms, Part (p, 8) s) ∧ ∃ l, Chained m (Node ms p k) (readLE m p 8) l ∧
      l.Pairwise (fun x y => Apart (x, 24 + k) (y, 24 + k)) ∧ l.length ≤ n ∧ f = valueAt m k l

variable {m m' : Memory} {k n : Nat} {ms ms' : List (Word × Nat)} {p a x y sp : Word}
  {l l' : List Word} {ok ok' : Word → Prop} {key : List (BitVec 8)}
  {f : List (BitVec 8) → Option Word}

/-- All nodes have the property. -/
theorem Chained.all (h : Chained m ok a l) : ∀ x ∈ l, ok x := by
  induction l generalizing a with
  | nil => exact fun _ mem => by cases mem
  | cons y l ih => exact List.forall_mem_cons.mpr ⟨h.2.2.1, ih h.2.2.2⟩

/-- Only the pointers of the nodes matter. -/
theorem Chained.same (h : Chained m ok a l)
    (same : ∀ x ∈ l, ok x → ok' x ∧ readLE m' (x + 8#64) 8 = readLE m (x + 8#64) 8) :
    Chained m' ok' a l := by
  induction l generalizing a with
  | nil => exact h
  | cons y l ih =>
    obtain ⟨at_, some, one, rest⟩ := h
    obtain ⟨one', eq⟩ := same y (.head _) one
    refine ⟨at_, some, one', ?_⟩
    rw [eq]
    exact ih rest fun x mem => same x (.tail _ mem)

/-- The memory determines the list. -/
theorem Chained.unique (h : Chained m ok a l) (h' : Chained m ok' a l') : l = l' := by
  induction l generalizing a l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons y l' => exact absurd (h'.1.symm.trans h) h'.2.1
  | cons x l ih =>
    cases l' with
    | nil => exact absurd (h.1.symm.trans h') h.2.1
    | cons y l' =>
      obtain rfl := h.1.symm.trans h'.1
      rw [ih h.2.2.2 h'.2.2.2]

/-- The bytes of a node belong to its ranges. -/
theorem Node.inside (h : Node ms p k x) (small : k ≤ 36) (hit : Hits (x, 24 + k) y) :
    ∃ s ∈ ms, Hits s y := by
  by_cases low : Hits (x, 8) y
  · obtain ⟨s, mem, part⟩ := h.value
    exact ⟨s, mem, part y low⟩
  · obtain ⟨s, mem, part⟩ := h.rest
    refine ⟨s, mem, part y ?_⟩
    have hit : (y - x).toNat < 24 + k := hit
    have low : ¬(y - x).toNat < 8 := low
    change (y - (x + 8#64)).toNat < 16 + k
    bv_omega

/-- Two memories that agree on the ranges agree on a node. -/
theorem Node.same (h : Node ms p k x) (small : k ≤ 36) (same : ∀ s ∈ ms, Same s m m') :
    Same (x, 24 + k) m m' := fun y hit => by
  obtain ⟨s, mem, own⟩ := h.inside small hit
  exact same s mem y own

/-- A node in other ranges. -/
theorem Node.wider (h : Node ms p k x) (sub : ∀ s ∈ ms, s ∈ ms') : Node ms' p k x :=
  { h with
    value := h.value.imp fun s h => ⟨sub s h.1, h.2⟩
    rest := h.rest.imp fun s h => ⟨sub s h.1, h.2⟩ }

/-- The words of a node that has not changed. -/
theorem node_reads (same : Same (x, 24 + k) m m') (small : k ≤ 36) :
    readLE m' x 8 = readLE m x 8 ∧ readLE m' (x + 8#64) 8 = readLE m (x + 8#64) 8 ∧
      readLE m' (x + 16#64) 8 = readLE m (x + 16#64) 8 ∧
      keyAt m' (x + 24#64) k = keyAt m (x + 24#64) k := by
  refine ⟨same.read (first_part (by omega)),
    same.read (part_at (i := 8) (j := 8) (by omega) (by omega)),
    same.read (part_at (i := 16) (j := 8) (by omega) (by omega)),
    List.map_congr_left fun i mem => ?_⟩
  have := List.mem_range.mp mem
  exact same _ (part_at (a := x) (i := 24) (j := k) (n := 24 + k) le_rfl (by omega) _
    (hits_offset this))

/-- Memories that agree on the nodes agree on the values. -/
theorem valueAt_same (small : k ≤ 36) (same : ∀ x ∈ l, Same (x, 24 + k) m m') :
    valueAt m' k l key = valueAt m k l key := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨one, all⟩ := List.forall_mem_cons.mp same
    obtain ⟨value, -, mark, name⟩ := node_reads one small
    simp only [valueAt, nodeAt, mark, name]
    split
    · rw [Option.map_some, Option.map_some, value]
    · exact ih all

/-- The memory determines the contents of a map. -/
theorem assoc_key (h : assoc k m p ms f n) {l : List Word}
    (chain : Chained m ok (readLE m p 8) l) : f key = valueAt m k l key := by
  obtain ⟨-, l', chain', -, -, rfl⟩ := h
  rw [chain.unique chain']

/-- Only the ranges of the map matter. -/
theorem assoc_same (small : k ≤ 36) (h : assoc k m p ms f n) (same : ∀ s ∈ ms, Same s m m') :
    assoc k m' p ms f n := by
  obtain ⟨⟨s, mem, part⟩, l, chain, apart, few, rfl⟩ := h
  have header : Same (p, 8) m m' := fun x hit => same s mem x (part x hit)
  have nodes : ∀ x ∈ l, Same (x, 24 + k) m m' := fun x own =>
    (chain.all x own).same small same
  refine ⟨⟨s, mem, part⟩, l, ?_, apart, few,
    funext fun _ => (valueAt_same small nodes).symm⟩
  rw [header.read fun _ => id]
  exact chain.same fun x own one => ⟨one, (node_reads (nodes x own) small).2.1⟩

/-- A larger bound is no error. -/
theorem assoc_more {n' : Nat} (h : assoc k m p ms f n) (le : n ≤ n') : assoc k m p ms f n' := by
  obtain ⟨header, l, chain, apart, few, rfl⟩ := h
  exact ⟨header, l, chain, apart, few.trans le, rfl⟩

/-- A header of zero is the empty map. -/
theorem assoc_empty (header : ∃ s ∈ ms, Part (p, 8) s) (zero : readLE m p 8 = 0#64) :
    assoc k m p ms (fun _ => none) 0 :=
  ⟨header, [], zero, .nil, le_rfl, rfl⟩

open Classical in
/-- The nodes of the list at `p`. -/
noncomputable def nodesOf (m : Memory) (p : Word) : List Word :=
  if h : ∃ l, Chained m (fun _ => True) (readLE m p 8) l then h.choose else []

/-- The node with the value of the key in the map at `p`. -/
noncomputable def lookup (k : Nat) (m : Memory) (p : Word) (key : List (BitVec 8)) :
    Option Word :=
  nodeAt m k (nodesOf m p) key

/-- A lookup finds the value that the map gives. A node that it finds can be read. -/
theorem lookup_spec (h : assoc k m p ms f n) :
    (lookup k m p key).map (fun x => readLE m x 8) = f key ∧
      ∀ x, lookup k m p key = some x → Node ms p k x := by
  obtain ⟨-, l, chain, -, -, rfl⟩ := h
  have any : ∃ l, Chained m (fun _ => True) (readLE m p 8) l :=
    ⟨l, chain.same fun _ _ _ => ⟨trivial, rfl⟩⟩
  have same : nodesOf m p = l := by
    rw [nodesOf, dite_eq_left any]
    exact any.choose_spec.unique chain
  have among (l' : List Word) (x : Word) (found : nodeAt m k l' key = some x) : x ∈ l' := by
    induction l' with
    | nil => cases found
    | cons y l' ih =>
      rw [nodeAt] at found
      split at found
      · exact Option.some.inj found ▸ .head _
      · exact .tail _ (ih found)
  unfold lookup
  rw [same]
  exact ⟨rfl, fun x found => chain.all x (among l x found)⟩

/-- The bytes of a new node: the value `v`, the first pointer of the map, no mark and the
key at `key`. -/
def nodeByte (m : Memory) (p key v : Word) (i : Nat) : BitVec 8 :=
  if i < 8 then v.extractLsb' (8 * i) 8
  else if i < 16 then m (p + BitVec.ofNat 64 (i - 8))
  else if i < 24 then 0 else m (key + BitVec.ofNat 64 (i - 24))

/-- The memory with one more node. -/
def pushNode (m : Memory) (p key v : Word) (k : Nat) : Memory :=
  storeLE 8 (take m (24 + k) (nodeByte m p key v)) p (next m)

variable {serve : Word → State → State} {key_ v w : Word} {rs old : List (Word × Nat)}

private theorem pushNode_changes :
    Changes [(p, 8)] (take m (24 + k) (nodeByte m p key_ v)) (pushNode m p key_ v k) :=
  changes_store .refl (fun _ => id) (.head _) _

/-- The room that a node needs. -/
theorem node_room (small : k ≤ 36) (room : 64 ≤ heap.room m) :
    8 * ((24 + k + 7) / 8) ≤ heap.room m := by omega

/-- One more node is a step of the library. -/
theorem pushNode_grows (small : k ≤ 36) (room : 64 ≤ heap.room m) (header : Header m p)
    (mine : ∃ s ∈ rs, Part (p, 8) s) : Grows sp rs 64 m (pushNode m p key_ v k) := by
  refine ((take_grows (node_room small room)).le (d := 64) (by omega)).trans (d := 0)
    (.writes pushNode_changes ?_ ?_)
  · rintro s (_ | ⟨_, mem⟩) x hit
    · exact ⟨(header x hit).2.2, (header x hit).2.1⟩
    · cases mem
  · obtain ⟨t, own, part⟩ := mine
    rintro s (_ | ⟨_, mem⟩) x hit _ off
    · exact outside_iff.mp off t own (part x hit)
    · cases mem

/-- The node is new. -/
theorem pushNode_fresh (small : k ≤ 36) (room : 64 ≤ heap.room m) (header : Header m p) :
    Fresh (program serve) m (pushNode m p key_ v k) old (next m, 24 + k) := fun x hit => by
  have := take_fresh (serve := serve) (f := nodeByte m p key_ v) (old := old) (node_room small room)
    x hit
  refine ⟨this.1, this.2.1, ?_, this.2.2.2⟩
  change heap.live _ x
  rw [(view_changes (pushNode_changes (key_ := key_) (v := v) (k := k)) ?_).1]
  · exact this.2.2.1
  · rintro s (_ | ⟨_, mem⟩) x hit
    · exact (header x hit).2.1
    · cases mem

/-- All bytes in use outside the header stay the same. -/
theorem pushNode_old (small : k ≤ 36) (room : 64 ≤ heap.room m) (live : heap.live m x)
    (plain : ¬heap.records x) (off : ¬Hits (p, 8) x) : pushNode m p key_ v k x = m x :=
  (ite_eq_right off).trans ((take_grows (sp := x) (rs := []) (node_room small room)).kept x
    ⟨live, plain, .inr le_rfl⟩ fun _ mem => by cases mem)

/-- A new node does not meet a range that was in use. -/
theorem pushNode_apart (small : k ≤ 36) (room : 64 ≤ heap.room m) {s : Word × Nat}
    (used : ∀ x, Hits s x → heap.live m x) : Apart s (next m, 24 + k) := fun x hit other => by
  obtain ⟨_, mem, _⟩ := (take_fresh (serve := fun _ => id) (f := fun _ => 0)
    (node_room small room) (old := []) x other).2.2.2 (used x hit)
  cases mem

/-- The bytes of the new node. -/
theorem pushNode_byte (small : k ≤ 36) (room : 64 ≤ heap.room m) (header : Header m p) {i : Nat}
    (lt : i < 24 + k) :
    pushNode m p key_ v k (next m + BitVec.ofNat 64 i) = nodeByte m p key_ v i :=
  (ite_eq_right fun other => pushNode_apart small room (fun x hit => (header x hit).1) _ other
    (hits_offset lt)).trans (take_byte (node_room small room) lt)

/-- The words and the key of the new node. -/
theorem pushNode_reads (small : k ≤ 36) (room : 64 ≤ heap.room m) (header : Header m p) :
    readLE (pushNode m p key_ v k) p 8 = next m ∧ readLE (pushNode m p key_ v k) (next m) 8 = v ∧
      readLE (pushNode m p key_ v k) (next m + 8#64) 8 = readLE m p 8 ∧
      readLE (pushNode m p key_ v k) (next m + 16#64) 8 = 0#64 ∧
      keyAt (pushNode m p key_ v k) (next m + 24#64) k = keyAt m key_ k := by
  have byte {i : Nat} (lt : i < 24 + k) :=
    pushNode_byte (key_ := key_) (v := v) small room header lt
  refine ⟨read_eight _ _ _, ?_, ?_, ?_, ?_⟩
  · refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    have := byte (i := i / 8) (by omega)
    rw [readLE_bit _ _ (by decide), decide_eq_true (by omega), Bool.true_and, Tokenizer.word,
      this, nodeByte, ite_eq_left (by omega), BitVec.getLsbD_extractLsb',
      decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and, Nat.div_add_mod]
  · refine read_copied fun i lt => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, byte (by omega), nodeByte, ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · have : readLE (pushNode m p key_ v k) (next m + 16#64) 8 = readLE (fun _ => 0) 0 8 := by
      refine read_copied fun i lt => ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, byte (by omega), nodeByte, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
    exact this.trans (by decide)
  · refine List.map_congr_left fun i mem => ?_
    have := List.mem_range.mp mem
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, byte (by omega), nodeByte, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- One more node sets the value of the key at `key_`. The caller may still write the value. -/
theorem assoc_push (small : k ≤ 36) (h : assoc k m p ms f n)
    (used : ∀ s ∈ ms, ∀ x, Hits s x → heap.live m x ∧ ¬heap.records x ∧ access.writable x)
    (room : 64 ≤ heap.room m)
    (same : ∀ s ∈ ms, Same s (pushNode m p key_ v k) m')
    (rest : Same (next m + 8#64, 16 + k) (pushNode m p key_ v k) m')
    (value : readLE m' (next m) 8 = w) :
    assoc k m' p ((next m, 8) :: (next m + 8#64, 16 + k) :: ms)
      (Function.update f (keyAt m key_ k) (some w)) (n + 1) := by
  obtain ⟨⟨t, mem, part⟩, l, chain, apart, few, rfl⟩ := h
  have header : Header m p := fun x hit => used t mem x (part x hit)
  obtain ⟨head, -, link, mark, name⟩ := pushNode_reads (key_ := key_) (v := v) small room header
  have old x (one : Node ms p k x) : Same (x, 24 + k) m m' := fun y hit => by
    obtain ⟨s, own, at_⟩ := one.inside small hit
    refine (same s own y at_).trans (pushNode_old small room (used s own y at_).1
      (used s own y at_).2.1 fun other => ?_)
    exact one.off y other hit
  have away x (one : Node ms p k x) : Apart (x, 24 + k) (next m, 24 + k) :=
    pushNode_apart small room fun y hit => by
      obtain ⟨s, own, at_⟩ := one.inside small hit
      exact (used s own y at_).1
  have nodes : ∀ x ∈ l, Same (x, 24 + k) m m' := fun x own => old x (chain.all x own)
  have inner : Part (next m + 8#64, 8) (next m + 8#64, 16 + k) := first_part (by omega)
  have mid : Part (next m + 16#64, 8) (next m + 8#64, 16 + k) := by
    have := part_at (a := next m + 8#64) (i := 8) (j := 8) (n := 16 + k) (by omega) (by omega)
    rwa [BitVec.add_assoc] at this
  have keys : keyAt m' (next m + 24#64) k = keyAt m key_ k := by
    rw [← name]
    refine List.map_congr_left fun i own => ?_
    have := List.mem_range.mp own
    have inside := part_at (a := next m + 8#64) (i := 16) (j := k) (n := 16 + k) le_rfl (by omega)
    rw [BitVec.add_assoc] at inside
    exact rest _ (inside _ (hits_offset this))
  have value_part : Part (next m, 8) (next m, 24 + k) := first_part (by omega)
  have rest_part : Part (next m + 8#64, 16 + k) (next m, 24 + k) :=
    part_at (i := 8) (by omega) (by omega)
  refine ⟨⟨t, .tail _ (.tail _ mem), part⟩, next m :: l, ⟨?_, next_some, ?_, ?_⟩,
    List.pairwise_cons.mpr ⟨fun x own z one two => away x (chain.all x own) z two one, apart⟩,
    Nat.succ_le_succ few, ?_⟩
  · rw [(show Same (p, 8) (pushNode m p key_ v k) m' from
        fun x hit => same t mem x (part x hit)).read
      fun _ => id, head]
  · refine ⟨(take_owned (n := 24 + k) 8 rfl (node_room small room)).toShown,
      ⟨_, .head _, fun _ => id⟩, ⟨_, .tail _ (.head _), fun _ => id⟩, ?_⟩
    exact pushNode_apart small room fun x hit => (header x hit).1
  · rw [rest.read inner, link]
    exact chain.same fun x own one => ⟨one.wider fun _ h => .tail _ (.tail _ h),
      (node_reads (nodes x own) small).2.1⟩
  · funext key
    rw [Function.update_apply]
    simp only [valueAt, nodeAt, rest.read mid, mark, keys, true_and]
    by_cases eq : keyAt m key_ k = key
    · rw [ite_eq_left eq.symm, ite_eq_left eq, Option.map_some, value]
    · rw [ite_eq_right (Ne.symm eq), ite_eq_right eq]
      exact (valueAt_same small nodes).symm

end BtcLean.Impl.ISA.RV64.Chain.Model
