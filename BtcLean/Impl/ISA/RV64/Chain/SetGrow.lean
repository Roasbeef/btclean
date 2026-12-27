import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.RV64.Chain.SetProbe

/-!
  # A new node of a set in Core on RV64

  Checked claims:
  * `SetAt.added`: the set with the new node.
  * `set_grown`: the memory after the request, the copy of the outpoint, the change
    of the tree and the new number of nodes holds this set.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m1 m mid heap fin : Memory}
  {r u : Nat → Word} {cell h x y : Word} {t t' : Shape} {key : Word → OutPoint} {k : OutPoint}
  {R : List (Word × Nat)} {c : Nat} {post : State → Prop} {xs ys : List Word}

/-- The program may use a new block. -/
theorem granted_own {n : Nat} {S : List (Word × Nat)} (grant : H.Grant S m heap n x) :
    Owned p.readable p.writable 16 (x, n) :=
  ⟨⟨grant.aligned, grant.fits.le, fun i lt => (H.usable _ _ (grant.fresh i lt)).1⟩,
    grant.fits.le, fun i lt => (H.usable _ _ (grant.fresh i lt)).2⟩

/-- Four more bytes of a copy. -/
theorem copy_four {a b : Word} {n : Nat} (copy : Copy m heap a b n)
    (same : readLE heap (a + BitVec.ofNat 64 n) 4 = readLE m (b + BitVec.ofNat 64 n) 4) :
    Copy m heap a b (n + 4) := fun i lt => by
  by_cases less : i < n
  · exact copy i less
  · have one := readLE_byte heap (a + BitVec.ofNat 64 n) (w := 4) (i := i - n) (by decide)
      (by omega)
    have two := readLE_byte m (b + BitVec.ofNat 64 n) (w := 4) (i := i - n) (by decide) (by omega)
    rw [same, two, word, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.add_sub_cancel' (Nat.not_lt.mp less)] at one
    exact one.symm

/-- The low half of a word that was sign extended. -/
theorem low_extended (v : BitVec 32) :
    (((v.signExtend 64) >>> 0).setWidth 32).setWidth 64 = v.setWidth 64 := by
  have same : (v.signExtend 64).setWidth 32 = v := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_setWidth, BitVec.toNat_signExtend, BitVec.toNat_setWidth_of_le (by decide)]
    have := v.isLt
    split <;> omega
  rw [BitVec.ushiftRight_zero, same]

/-- A stored word that was read with a sign extension. -/
theorem low_signed (m : Memory) (a : Word) : (((((readLE m a 4).setWidth 32).signExtend 64) >>>
    0).setWidth 32).setWidth 64 = readLE m a 4 := by
  rw [low_extended, clip_four]

/-- The outpoints with the new one. -/
abbrev withKey (key : Word → OutPoint) (x : Word) (k : OutPoint) : Word → OutPoint :=
  Function.update key x k

/-- The set with the new node `x`. -/
theorem SetAt.added (set : SetAt p H h t key m1 heap) (split : Split t key k xs [] ys)
    (strict : ∀ y ∈ xs, keyOf (key y) < keyOf k) (own : Owned p.readable p.writable 8 (x, 72))
    (new : Unused H m1 (x, 72)) (gap : ∀ y ∈ t.list, Apart (x, 72) (y, 72))
    (tree : SetHeader fin h t') (order : t'.list = xs ++ x :: ys) (holds : Holds (x + 32#64) k fin)
    (live : H.block fin x 72) (blocks : ∀ y ∈ t.list, H.block fin y 72)
    (values : ∀ y ∈ t.list, Copy heap fin (y + 32#64) (y + 32#64) 36) :
    SetAt p H h t' (withKey key x k) m1 fin ∧
      (t'.list.map (withKey key x k)).Perm (k :: t.list.map key) := by
  have old : t.list = xs ++ ys := by simpa using split.order
  have other (y : Word) (mem : y ∈ t.list) : withKey key x k y = key y :=
    Function.update_of_ne (fun same => by
      subst same
      exact gap y mem _ (hits_offset (i := 0) (by decide)) (hits_offset (by decide))) _ _
  have mine : withKey key x k x = k := Function.update_self ..
  have mem (y : Word) : y ∈ t'.list ↔ y = x ∨ y ∈ t.list := by
    rw [order, old]
    simp only [List.mem_append, List.mem_cons]
    tauto
  have inXs (y : Word) (inside : y ∈ xs) : y ∈ t.list := by simp [old, inside]
  have inYs (y : Word) (inside : y ∈ ys) : y ∈ t.list := by simp [old, inside]
  refine ⟨⟨set.object, set.taken, tree, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro y inside
    rcases (mem y).mp inside with rfl | inside
    · exact own
    · exact set.own y inside
  · intro y inside
    rcases (mem y).mp inside with rfl | inside
    · exact live
    · exact blocks y inside
  · intro y inside
    rcases (mem y).mp inside with rfl | inside
    · exact new
    · exact set.new y inside
  · have before := set.apart
    rw [old] at before
    rw [order]
    refine List.pairwise_append.mpr ⟨(List.pairwise_append.mp before).1, List.pairwise_cons.mpr
      ⟨fun y inside => gap y (inYs y inside), (List.pairwise_append.mp before).2.1⟩, ?_⟩
    intro y first z second
    rcases List.mem_cons.mp second with rfl | second
    · exact (gap y (inXs y first)).symm
    · exact (List.pairwise_append.mp before).2.2 y first z second
  · intro y inside
    rcases (mem y).mp inside with rfl | inside
    · rwa [mine]
    · rw [other y inside]
      exact (set.holds y inside).copied (values y inside)
  · have before := set.sorted
    rw [old] at before
    obtain ⟨one, two, cross⟩ := List.pairwise_append.mp before
    rw [order]
    refine List.pairwise_append.mpr ⟨?_, List.pairwise_cons.mpr ⟨fun y inside => ?_, ?_⟩, ?_⟩
    · exact one.imp_of_mem fun {a b} left right less => by
        rwa [other a (inXs a left), other b (inXs b right)]
    · rw [mine, other y (inYs y inside)]
      exact split.high y inside
    · exact two.imp_of_mem fun {a b} left right less => by
        rwa [other a (inYs a left), other b (inYs b right)]
    · intro y first z second
      rw [other y (inXs y first)]
      rcases List.mem_cons.mp second with rfl | second
      · rw [mine]
        exact strict y first
      · rw [other z (inYs z second)]
        exact cross y first z second
  · rw [order, old, List.map_append, List.map_cons, mine]
    rw [List.map_congr_left fun y inside => other y (inXs y inside),
      List.map_congr_left fun y inside => other y (inYs y inside), List.map_append]
    exact List.perm_middle

/-- An outpoint that was copied. -/
theorem Holds.moved {a b : Word} (h : Holds a k m) (copy : Copy m heap b a 36) :
    Holds b k heap := by
  refine ⟨fun i lt => ?_, ?_⟩
  · have := k.txid.length_val
    exact (copy i (by rw [Hash256.bytes, this] at lt; omega)).trans (h.txid i lt)
  · rw [show readLE heap (b + 32#64) 4 = readLE m (a + 32#64) 4 by rv_fact]
    exact h.vout

/-- Two nodes are the same or apart. -/
theorem SetAt.both (set : SetAt p H h t key m1 m) (one : x ∈ t.list) (two : y ∈ t.list) :
    x = y ∨ Apart (x, 72) (y, 72) := by
  let R (x y : Word) : Prop := x = y ∨ Apart (x, 72) (y, 72)
  have symm : Std.Symm R := ⟨fun _ _ either => either.imp Eq.symm Apart.symm⟩
  exact List.Pairwise.forall_of_forall (R := R) (fun _ _ => .inl rfl)
    (set.apart.imp fun apart => .inr apart) one two

/-- The place of the new node in the tree. A18 tells the side and `y` is the parent. -/
def Side (t : Shape) (h y b : Word) (xs ys : List Word) (m : Memory) : Prop :=
  (b = 1#64 ∧ (t = .leaf ∧ y = h ∨ ys.head? = some y ∧ readLE m (y + 16#64) 8 = 0#64)) ∨
    (b = 0#64 ∧ xs.getLast? = some y ∧ readLE m (y + 24#64) 8 = 0#64)

/-- The effect of the insertion. -/
def Inserted (p : Permissions) (H : Heap (Data p)) (h : Word) (t : Shape) (key : Word → OutPoint)
    (k : OutPoint) (m1 heap : Memory) : Prop :=
  ∃ t' key', SetAt p H h t' key' m1 heap ∧ (t'.list.map key').Perm (k :: t.list.map key)

/-- The ranges that the insertion may change. -/
abbrev insertRanges (h : Word) (t : Shape) (r : Nat → Word) : List (Word × Nat) :=
  t.list.map (·, 72) ++ [(h, 40), (r 2 - 4192#64, 4192)]

/-- The place is still free if the nodes keep their bytes. -/
theorem Side.copied {b : Word} (side : Side t h y b xs ys heap) (split : Split t key k xs [] ys)
    (nodes : ∀ y ∈ t.list, Copy heap mid y y 72) : Side t h y b xs ys mid := by
  have order : t.list = xs ++ ys := by simpa using split.order
  rcases side with ⟨b1, empty | ⟨first, free⟩⟩ | ⟨b0, last, free⟩
  · exact .inl ⟨b1, .inl empty⟩
  · have := nodes y (by simp [order, List.mem_of_mem_head? first])
    exact .inl ⟨b1, .inr ⟨first, by rv_fact⟩⟩
  · have := nodes y (by simp [order, List.mem_of_getLast? last])
    exact .inr ⟨b0, last, by rv_fact⟩

/-- The links of the nodes leave the outpoint of the node `z` alone. -/
theorem links_clear {s : Word} {q : Word × Nat} {z : Word} {ns : List Word}
    (mem : q ∈ (s, 4096) :: List.map links (x :: h :: ns)) (gap : Apart (s, 4096) (z, 72))
    (new : z = x ∨ Apart (x, 72) (z, 72)) (head : Apart (h, 40) (z, 72))
    (rest : ∀ y ∈ ns, z = y ∨ Apart (y, 72) (z, 72)) : Apart q (z + 32#64, 36) := by
  have slice : Part (z + 32#64, 36) (z, 72) :=
    .at_ (s := (z, 72)) 32#64 36 (Nat.le_of_ble_eq_true rfl)
  have self : Apart (z, 32) (z + 32#64, 36) := by region
  simp only [List.map_cons, List.mem_cons, List.mem_map] at mem
  rcases mem with rfl | rfl | rfl | ⟨y, mem, rfl⟩
  · exact gap.mono_right slice
  · rcases new with rfl | new
    · exact self
    · exact (new.mono (Part.head (by decide))).mono_right slice
  · exact (head.mono (Part.head (by decide))).mono_right slice
  · rcases rest y mem with rfl | rest
    · exact self
    · exact (rest.mono (Part.head (by decide))).mono_right slice

/-- The memory with the new node holds the set with the new outpoint. -/
theorem set_grown {s : Word} {out e : Memory} (set : SetAt p H h t key m1 heap)
    (split : Split t key k xs [] ys) (strict : ∀ y ∈ xs, keyOf (key y) < keyOf k)
    (grant : H.Grant [(s, 4096)] heap out 72 x) (stores : Changes [(x + 32#64, 36)] out mid)
    (copied : Holds (x + 32#64) k mid)
    (linked : Changes ((s, 4096) :: List.map links (x :: h :: t.list)) mid fin)
    (counted : Changes [(h + 32#64, 8)] fin e) (tree : SetHeader fin h t')
    (order : t'.list = xs ++ x :: ys) (stack : H.Owned m1 s 4096) (stackNow : H.Owned heap s 4096)
    (mine : H.Owned heap h 40) (before : ∀ b, Unused H heap b → Unused H m1 b) :
    Inserted p H h t key k m1 e ∧
      Since H [] (t.list.map (·, 72) ++ [(h, 40), (s, 4096)]) 1 heap e := by
  have since : Since H [] [(s, 4096)] 1 heap out := .grant grant
  have all : Changes ((x, 72) :: (t.list.map (·, 72) ++ [(h, 40), (s, 4096)])) out e := by
    refine ((stores.parts fun q mem => ?_).trans (linked.parts fun q mem => ?_)).trans
      (counted.parts fun q mem => ?_)
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨(x, 72), .head _, .at_ (s := (x, 72)) 32#64 36 (Nat.le_of_ble_eq_true rfl)⟩
    · simp only [List.map_cons, List.mem_cons, List.mem_map] at mem
      rcases mem with rfl | rfl | rfl | ⟨y, mem, rfl⟩
      · exact ⟨_, by simp, .refl⟩
      · exact ⟨(x, 72), .head _, .head (by decide)⟩
      · exact ⟨(h, 40), by simp, .head (by decide)⟩
      · exact ⟨(y, 72), by simp [mem], .head (by decide)⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨(h, 40), by simp, .at_ (s := (h, 40)) 32#64 8 (Nat.le_of_ble_eq_true rfl)⟩
  have taken : ∀ q ∈ (x, 72) :: (t.list.map (·, 72) ++ [(h, 40), (s, 4096)]),
      H.Owned out q.1 q.2 := by
    intro q mem
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | ⟨y, mem, rfl⟩ | rfl | rfl
    · exact H.inside _ _ _ grant.live
    · exact since.owned (H.inside _ _ _ (set.live y mem))
    · exact since.owned mine
    · exact since.owned stackNow
  have total : Since H [] (t.list.map (·, 72) ++ [(h, 40), (s, 4096)]) 1 heap e :=
    (since.parts fun q mem => ⟨q, by simp_all, .refl⟩).trans (.changes all taken) (by simp)
      fun q mem => (List.mem_cons.mp mem).elim (fun same => .inr (same ▸ unused_grant grant))
        fun mem => .inl ⟨q, mem, .refl⟩
  have order' : t.list = xs ++ ys := by simpa using split.order
  have fresh := unused_grant grant
  have old (y : Word) (mem : y ∈ t.list) : Apart (x, 72) (y, 72) :=
    fresh.apart (H.inside heap y 72 (set.live y mem))
  have headGap : Apart (h, 40) (x, 72) := (fresh.apart mine).symm
  have stackGap : Apart (s, 4096) (x, 72) := (fresh.apart stackNow).symm
  have last (z : Word) (head : Apart (h, 40) (z, 72)) : Apart (h + 32#64, 8) (z, 72) :=
    head.mono (.at_ (s := (h, 40)) 32#64 8 (Nat.le_of_ble_eq_true rfl))
  have slice (z : Word) : Part (z + 32#64, 36) (z, 72) :=
    .at_ (s := (z, 72)) 32#64 36 (Nat.le_of_ble_eq_true rfl)
  have values (z : Word) (gap : Apart (s, 4096) (z, 72))
      (new : z = x ∨ Apart (x, 72) (z, 72)) (head : Apart (h, 40) (z, 72))
      (rest : ∀ y ∈ t.list, z = y ∨ Apart (y, 72) (z, 72)) :
      Copy mid e (z + 32#64) (z + 32#64) 36 := fun i lt =>
    (changes_copy counted (a := z + 32#64) (n := 36) (by
      simpa using (last z head).mono_right (slice z)) i lt).trans
      (changes_copy linked (fun q mem => links_clear mem gap new head rest) i lt)
  have blocks := (Heap.same all taken).2.1
  have nodeHead (y : Word) (mem : y ∈ t'.list) : Apart (h, 40) (y, 72) := by
    simp only [order, List.mem_append, List.mem_cons] at mem
    rcases mem with mem | rfl | mem
    · exact set.gap set.taken (by simp [order', mem])
    · exact headGap
    · exact set.gap set.taken (by simp [order', mem])
  have own : Owned p.readable p.writable 8 (x, 72) := by
    have := granted_own grant
    region
  have after : SetHeader e h t' := tree.copied
    (changes_copy counted (by
      simpa using (by region : Apart (h + 32#64, 8) (h, 32))))
    fun y mem => changes_copy counted (by
      simpa using (last y (nodeHead y mem)).mono_right (.head (by decide)))
  have before' (y : Word) (mem : y ∈ t.list) : Copy heap mid (y + 32#64) (y + 32#64) 36 := by
    have one := since.copy (H.inside heap y 72 (set.live y mem))
      (by simpa using set.gap stack mem)
    have two := changes_copy stores (a := y + 32#64) (n := 36)
      (by simpa using ((old y mem).mono (slice x)).mono_right (slice y))
    exact fun i lt => (two i lt).trans (copy_slice (o := 32) one (by decide) i lt)
  have added := set.added (fin := e) (x := x) split strict own (before _ fresh) old after order
    (copied.copied (values x stackGap (.inl rfl) headGap fun y mem => .inr (old y mem).symm))
    (blocks ▸ grant.live) (fun y mem => blocks ▸ grant.blocks y 72 (set.live y mem))
    fun y mem i lt => (values y (set.gap stack mem) (.inr (old y mem)) (set.gap set.taken mem)
      (fun z inside => (set.both mem inside).imp_right Apart.symm) i lt).trans (before' y mem i lt)
  exact ⟨⟨t', _, added⟩, total⟩

end BtcLean.Impl.ISA.RV64.Chain
