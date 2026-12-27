import BtcLean.Impl.ISA.RV64.Chain.SetFrame

/-!
  # The walk to the place of a new outpoint in Core on RV64

  The function starts at the root. It goes to the left if the outpoint is smaller
  than that of the node and to the right otherwise, until the child is missing.

  Checked claims:
  * `leads_descend`: the walk ends at a node with a free place. Exactly the nodes
    after this place have larger outpoints.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m1 m mid heap : Memory}
  {r u : Nat → Word} {cell h x q : Word} {t s : Shape} {key : Word → OutPoint} {k : OutPoint}
  {R : List (Word × Nat)} {c : Nat} {xs ys : List Word}

/-- Both results of `memcmp` decide whether the hash is smaller, larger or equal. -/
theorem hashes_equal {a b v w : Word} {x y : Hash256} (one : Spells a x.bytes m)
    (two : Spells b y.bytes m) (one' : Spells a x.bytes mid) (two' : Spells b y.bytes mid)
    (left : Order m a b 32 v) (right : Order mid b a 32 w) (noLess : ¬v.toInt < 0)
    (noMore : ¬w.toInt < 0) : x = y := by
  have lx : x.bytes.length = 32 := x.length_val
  have ly : y.bytes.length = 32 := y.length_val
  rw [order_less left one two lx ly] at noLess
  rw [order_less right two' one' ly lx] at noMore
  exact Subtype.ext (List.map_injective_iff.mpr (fun _ _ => UInt8.toNat_inj.mp)
    (le_antisymm (not_lt.mp noMore) (not_lt.mp noLess)))

/-- The nodes `xs` are not larger than the outpoint `k` and the nodes `ys` are larger.
The nodes `zs` between them are open. -/
structure Split (t : Shape) (key : Word → OutPoint) (k : OutPoint) (xs zs ys : List Word) :
    Prop where
  /-- All nodes. -/
  order : t.list = xs ++ (zs ++ ys)
  /-- The nodes before the place. -/
  low : ∀ x ∈ xs, ¬keyOf k < keyOf (key x)
  /-- The nodes behind the place. -/
  high : ∀ y ∈ ys, keyOf k < keyOf (key y)

/-- The node `x` and its right subtree are larger. -/
theorem Split.left {red : Bool} {l : Shape} (h : Split t key k xs (Shape.node red l x s).list ys)
    (sorted : t.list.Pairwise fun x y => keyOf (key x) < keyOf (key y))
    (less : keyOf k < keyOf (key x)) : Split t key k xs l.list (x :: (s.list ++ ys)) := by
  obtain ⟨order, low, high⟩ := h
  refine ⟨by simp [order, Shape.list], low, ?_⟩
  rw [order] at sorted
  simp only [Shape.list, List.append_assoc, List.cons_append, List.pairwise_append,
    List.pairwise_cons] at sorted
  have after := sorted.2.1.2.1.1
  simp only [List.mem_cons, List.mem_append]
  rintro y (rfl | mem | mem)
  · exact less
  · exact less.trans (after y (List.mem_append_left _ mem))
  · exact high y mem

/-- The node `x` and its left subtree are not larger. -/
theorem Split.right {red : Bool} {l : Shape} (h : Split t key k xs (Shape.node red l x s).list ys)
    (sorted : t.list.Pairwise fun x y => keyOf (key x) < keyOf (key y))
    (more : ¬keyOf k < keyOf (key x)) : Split t key k (xs ++ (l.list ++ [x])) s.list ys := by
  obtain ⟨order, low, high⟩ := h
  refine ⟨by simp [order, Shape.list], ?_, high⟩
  rw [order] at sorted
  simp only [Shape.list, List.append_assoc, List.cons_append, List.pairwise_append,
    List.pairwise_cons] at sorted
  have before := sorted.2.1.2.2
  simp only [List.mem_append, List.mem_singleton]
  rintro y (mem | mem | rfl)
  · exact low y mem
  · exact fun less => more (less.trans (before y mem x (.head _)))
  · exact more

/-- A tree at the null address has no nodes. -/
theorem Planted.empty (h : Planted m s 0#64 q) : s = .leaf := by
  cases s with
  | leaf => rfl
  | node => exact absurd h.1.symm h.2.1

/-- The facts that every step of the walk keeps. -/
structure Walking (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell h : Word)
    (t : Shape) (key : Word → OutPoint) (k : OutPoint) (r : Nat → Word) (m1 m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InsertSaved p lib cell r heap
  /-- The registers. -/
  regs : InsertRegs cell h r u
  /-- The changes. -/
  step : Since H [] [(r 2 - 4192#64, 4192)] 0 m heap
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- The set. -/
  set : SetAt p H h t key m1 heap
  /-- The outpoint. -/
  holds : Holds (r 11) k heap

/-- A call that changes only the stack below the frame leaves the nodes alone. -/
theorem Walking.copies (walk : Walking p lib H cell h t key k r m1 m u mid)
    (site : InsertSite p H h t key k R c r m1 m)
    (changes : Changes [(r 2 - 96#64 - 4096#64, 4096)] mid heap) :
    ∀ x ∈ t.list, Copy mid heap x x 72 := fun x mem => by
  have stack := site.stack
  exact changes_copy changes (by simpa using (walk.set.gap site.stackTaken mem).mono (by region))

/-- And a subtree. -/
theorem Walking.child {o : Word} (walk : Walking p lib H cell h t key k r m1 m u mid)
    (site : InsertSite p H h t key k R c r m1 m)
    (changes : Changes [(r 2 - 96#64 - 4096#64, 4096)] mid heap) (mem : x ∈ t.list)
    (at_ : o = 16#64 ∨ o = 24#64) (part : ∀ y ∈ s.list, y ∈ t.list)
    (tree : Planted mid s (readLE mid (x + o) 8) x) : Planted heap s (readLE heap (x + o) 8) x := by
  have copies := walk.copies site changes
  have here := copies x mem
  rw [show readLE heap (x + o) 8 = readLE mid (x + o) 8 by rcases at_ with rfl | rfl <;> rv_fact]
  exact tree.copied fun y inside i lt => copies y (part y inside) i (by omega)

/-- And it keeps the facts. -/
theorem Walking.call {w : Nat → Word} (walk : Walking p lib H cell h t key k r m1 m u mid)
    (site : InsertSite p H h t key k R c r m1 m) (regs : InsertRegs cell h r w)
    (changes : Changes [(r 2 - 96#64 - 4096#64, 4096)] mid heap) :
    Walking p lib H cell h t key k r m1 m w heap := by
  rw [show r 2 - 96#64 - 4096#64 = r 2 - 4192#64 by rw [BitVec.sub_sub]; rfl] at changes
  obtain ⟨saved, _, step, later, set, holds⟩ := walk
  have stackTaken := site.stackTaken
  have low : Part (r 2 - 4192#64, 4096) (r 2 - 4192#64, 4192) := by region
  have own := site.stack
  have same : Frozen p mid heap := changes_frozen changes (by simpa using by region)
  have part : H.Owned mid (r 2 - 4192#64) 4096 :=
    taken_part (step.owned (site.before.owned stackTaken)) low
  have last : Since H [] [(r 2 - 4192#64, 4096)] 0 mid heap :=
    .changes changes (by simpa using part)
  refine ⟨saved.copied (saved.host.frozen same) (saved.code.frozen same)
    (changes_copy changes (by simpa using by region)) (fixed_copy same saved.host.guardFixed), regs,
    step.before last (by simpa using low), later.frozen same, ?_, ?_⟩
  · exact set.since (step.owned (site.before.owned set.taken)) last
      (by simpa using taken_part stackTaken low) (by simpa using site.gap.mono low)
  · exact holds.copied (fixed_copy same site.given.fixed)

/-- The end of the walk. A8 is a node with a free place, A14 tells whether the place is
the left one. -/
structure Placed (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell h : Word)
    (t : Shape) (key : Word → OutPoint) (k : OutPoint) (r : Nat → Word) (m1 m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop extends
    Walking p lib H cell h t key k r m1 m u heap where
  /-- The outpoint of the node. -/
  u18 : u 18 = u 8 + 32#64
  /-- The place. -/
  place : ∃ xs ys, Split t key k xs [] ys ∧
    (u 14 = 1#64 ∧ ys.head? = some (u 8) ∧ readLE heap (u 8 + 16#64) 8 = 0#64 ∨
      u 14 = 0#64 ∧ xs.getLast? = some (u 8) ∧ readLE heap (u 8 + 24#64) 8 = 0#64)

set_option maxRecDepth 65536 in
/-- The step to the left child. -/
theorem stepLeft {post : State → Prop} (saved : InsertSaved p lib cell r heap)
    (regs : InsertRegs cell h r u) (u8 : u 8 = x) (u18 : u 18 = x + 32#64)
    (own : Owned p.readable p.writable 8 (x, 72))
    (stop : ∀ w, w 14 = 1#64 → w 8 = x → w 18 = x + 32#64 → InsertRegs cell h r w →
      readLE heap (x + 16#64) 8 = 0#64 →
      Leads p lib ⟨coreRV64SetInsertBase + 120#64, w, heap⟩ post)
    (go : ∀ w, w 8 = readLE heap (x + 16#64) 8 → InsertRegs cell h r w →
      readLE heap (x + 16#64) 8 ≠ 0#64 →
      Leads p lib ⟨coreRV64SetInsertBase + 48#64, w, heap⟩ post) :
    Leads p lib ⟨coreRV64SetInsertBase + 104#64, u, heap⟩ post := by
  obtain ⟨u2, u9, u19, u20, u21, kept⟩ := regs
  have code' := saved.code .setInsert
  rv_run code' 48 120
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine stop _ ?_ ?_ ?_ ?_ yes
    case refine_4 => constructor <;> rv_fact
    all_goals rv_fact
  · rv_run code' 48 120
    refine go _ ?_ ?_ no
    · rv_fact
    · constructor <;> rv_fact

set_option maxRecDepth 65536 in
/-- The step to the right child. -/
theorem stepRight {post : State → Prop} (saved : InsertSaved p lib cell r heap)
    (regs : InsertRegs cell h r u) (u8 : u 8 = x) (u18 : u 18 = x + 32#64)
    (own : Owned p.readable p.writable 8 (x, 72))
    (stop : ∀ w, w 14 = 0#64 → w 8 = x → w 18 = x + 32#64 → InsertRegs cell h r w →
      readLE heap (x + 24#64) 8 = 0#64 →
      Leads p lib ⟨coreRV64SetInsertBase + 120#64, w, heap⟩ post)
    (go : ∀ w, w 8 = readLE heap (x + 24#64) 8 → InsertRegs cell h r w →
      readLE heap (x + 24#64) 8 ≠ 0#64 →
      Leads p lib ⟨coreRV64SetInsertBase + 48#64, w, heap⟩ post) :
    Leads p lib ⟨coreRV64SetInsertBase + 114#64, u, heap⟩ post := by
  obtain ⟨u2, u9, u19, u20, u21, kept⟩ := regs
  have code' := saved.code .setInsert
  rv_run code' 48 120
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine stop _ ?_ ?_ ?_ ?_ yes
    case refine_4 => constructor <;> rv_fact
    all_goals rv_fact
  · rv_run code' 48 120
    refine go _ ?_ ?_ no
    · rv_fact
    · constructor <;> rv_fact

set_option maxRecDepth 65536 in
/-- The walk from the node `x`. -/
theorem leads_descend (cover : SetCover p lib H) (site : InsertSite p H h t key k R c r m1 m)
    (walk : Walking p lib H cell h t key k r m1 m u heap) (split : Split t key k xs s.list ys)
    (tree : Planted heap s x q) (u8 : u 8 = x) (some : x ≠ 0#64) :
    Leads p lib ⟨coreRV64SetInsertBase + 48#64, u, heap⟩
      (Reached (coreRV64SetInsertBase + 120#64) (Placed p lib H cell h t key k r m1 m)) := by
  induction s generalizing u heap x q xs ys with
  | leaf => exact absurd tree some
  | node red l a s left right =>
    obtain ⟨rfl, _, _, _, one, two⟩ := tree
    have mem : x ∈ t.list := by simp [split.order, Shape.list]
    have walk' := walk
    obtain ⟨saved, ⟨u2, u9, u19, u20, u21, kept⟩, step, later, set, holds⟩ := walk'
    have code' := saved.code .setInsert
    have host := saved.host
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host
    have site' := site
    obtain ⟨link, stack, stackTaken, _, _, _, _, given, _, _⟩ := site'
    have own := set.own x mem
    have gap := set.gap stackTaken mem
    have hash := set.holds x mem
    have shown := given.shown
    have fixed := given.fixed
    rv_run code'
    rv_call (leads_compare (n := 32) (al := 4) (be := 8) cover.moves) with q out changes order
    have inLeft (y : Word) (inside : y ∈ l.list) : y ∈ t.list := by
      simp [split.order, Shape.list, inside]
    have inRight (y : Word) (inside : y ∈ s.list) : y ∈ t.list := by
      simp [split.order, Shape.list, inside]
    have one := walk.child site changes mem (.inl rfl) inLeft one
    have two := walk.child site changes mem (.inr rfl) inRight two
    have walk := walk.call site (w := q) (by constructor <;> rv_fact) changes
    have order1 := order_less order holds.txid hash.txid k.txid.length_val (key x).txid.length_val
    rv_run code' 104 114
    have goLeft {w : Nat → Word} {fin : Memory}
        (walk : Walking p lib H cell h t key k r m1 m w fin)
        (w8 : w 8 = x) (w18 : w 18 = x + 32#64) (one : Planted fin l (readLE fin (x + 16#64) 8) x)
        (less : keyOf k < keyOf (key x)) : Leads p lib ⟨coreRV64SetInsertBase + 104#64, w, fin⟩
        (Reached (coreRV64SetInsertBase + 120#64) (Placed p lib H cell h t key k r m1 m)) := by
      have next := split.left set.sorted less
      refine stepLeft walk.saved walk.regs w8 w18 own (fun v v14 v8 v18 regs zero => ?_)
        fun v v8 regs some => left { walk with regs := regs } next one v8 some
      rw [zero] at one
      rw [one.empty] at next
      have done : Placed p lib H cell h t key k r m1 m v fin := ⟨{ walk with regs := regs },
        v18.trans (by rw [v8]), xs, _, next, .inl ⟨v14, by rw [v8]; rfl, by rwa [v8]⟩⟩
      exact .done ⟨rfl, done⟩
    have goRight {w : Nat → Word} {fin : Memory}
        (walk : Walking p lib H cell h t key k r m1 m w fin)
        (w8 : w 8 = x) (w18 : w 18 = x + 32#64) (two : Planted fin s (readLE fin (x + 24#64) 8) x)
        (more : ¬keyOf k < keyOf (key x)) : Leads p lib ⟨coreRV64SetInsertBase + 114#64, w, fin⟩
        (Reached (coreRV64SetInsertBase + 120#64) (Placed p lib H cell h t key k r m1 m)) := by
      have next := split.right set.sorted more
      refine stepRight walk.saved walk.regs w8 w18 own (fun v v14 v8 v18 regs zero => ?_)
        fun v v8 regs some => right { walk with regs := regs } next two v8 some
      rw [zero] at two
      rw [two.empty] at next
      have done : Placed p lib H cell h t key k r m1 m v fin := ⟨{ walk with regs := regs },
        v18.trans (by rw [v8]), _, ys, next, .inr ⟨v14, by rw [v8]; simp, by rwa [v8]⟩⟩
      exact .done ⟨rfl, done⟩
    refine leads_branch (fun less => ?_) fun noLess => ?_
    · exact goLeft walk (by rv_fact) (by rv_fact) one (keyOf_less.mpr (.inl (order1.mp less)))
    have here := walk.holds
    have node := walk.set.holds x mem
    rv_run code' 104 114
    rv_call (leads_compare (n := 32) (al := 8) (be := 4) cover.moves) with q fin changes back
    have two := walk.child site changes mem (.inr rfl) inRight two
    have one := walk.child site changes mem (.inl rfl) inLeft one
    have walk := walk.call site (w := q) (by constructor <;> rv_fact) changes
    have order2 := order_less back node.txid here.txid (key x).txid.length_val k.txid.length_val
    rv_run code' 104 114
    refine leads_branch (fun more => ?_) fun noMore => ?_
    · refine goRight walk (by rv_fact) (by rv_fact) two fun less => ?_
      exact absurd (keyOf_less.mpr (.inl (order2.mp more))) (lt_asymm less)
    have same : k.txid = (key x).txid :=
      hashes_equal holds.txid hash.txid here.txid node.txid order back noLess noMore
    have mine := holds.vout
    have other : readLE heap (x + 64#64) 4 = (key x).vout.toBitVec.setWidth 64 := by
      have := hash.vout
      rwa [BitVec.add_assoc] at this
    rv_run code' 104 114
    have number : (BitVec.signExtend 64 k.vout.toBitVec).toNat <
        (BitVec.signExtend 64 (key x).vout.toBitVec).toNat ↔ k.vout.toNat < (key x).vout.toNat :=
      signed_less
    obtain ⟨v2, v9, v19, v20, v21, kept⟩ := walk.regs
    have walk := { walk with regs := (by constructor <;> rv_fact : InsertRegs cell h r
      (put (put q 15 (BitVec.signExtend 64 (key x).vout.toBitVec)) 14
        (BitVec.signExtend 64 k.vout.toBitVec))) }
    have noSmaller (le : ¬k.vout.toNat < (key x).vout.toNat) : ¬keyOf k < keyOf (key x) :=
      fun less => (keyOf_less.mp less).elim (fun less => noLess (order1.mpr less))
        fun both => le both.2
    refine leads_branch (fun yes => ?_) fun no => ?_
    · refine goRight walk (by rv_fact) (by rv_fact) two (noSmaller fun less => ?_)
      exact absurd (number.mpr less) (by rw [yes]; exact Nat.lt_irrefl _)
    · rv_run code' 104 114
      refine leads_branch (fun le => ?_) fun more => ?_
      · exact goRight walk (by rv_fact) (by rv_fact) two
          (noSmaller fun less => Nat.not_lt.mpr le (number.mpr less))
      · exact goLeft walk (by rv_fact) (by rv_fact) one
          (keyOf_less.mpr (.inr ⟨same, number.mp (Nat.not_le.mp more)⟩))

end BtcLean.Impl.ISA.RV64.Chain
