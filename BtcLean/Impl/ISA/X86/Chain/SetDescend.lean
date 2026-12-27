import BtcLean.Impl.ISA.RV64.Chain.SetDescend
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.SetDescend.Walking

/-!
  # The walk to the place of a new outpoint in Core on x86-64

  The function starts at the root. It goes to the left if the outpoint is smaller
  than that of the node and to the right otherwise, until the child is missing.

  Checked claims:
  * `leads_descend`: the walk ends at a node with a free place. Exactly the nodes
    after this place have larger outpoints.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (Shape SetAt Since Holds Planted Split keyOf keyOf_less Order
  order_less hashes_equal)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m1 m mid heap : Memory}
  {r u : Nat → Word} {fs h x q : Word} {t s : Shape} {key : Word → OutPoint} {k : OutPoint}
  {R : List (Word × Nat)} {c : Nat} {xs ys : List Word} {g : Flags} {post : State → Prop}

/-- The end of the walk. RBX is a node with a free place, DL tells whether the place is
the left one. -/
structure Descended (p : Permissions) (H : Heap (UserData p)) (fs h : Word) (t : Shape)
    (key : Word → OutPoint) (k : OutPoint) (r : Nat → Word) (m1 m : Memory) (u : Nat → Word)
    (heap : Memory) : Prop extends Walking p H fs h t key k r m1 m u heap where
  /-- The outpoint of the node. -/
  u12 : u 12 = u 3 + 32#64
  /-- The place. -/
  place : ∃ xs ys, Split t key k xs [] ys ∧
    (u 2 = 1#64 ∧ ys.head? = some (u 3) ∧ readLE heap (u 3 + 16#64) 8 = 0#64 ∨
      u 2 = 0#64 ∧ xs.getLast? = some (u 3) ∧ readLE heap (u 3 + 24#64) 8 = 0#64)

set_option maxRecDepth 65536 in
/-- The step to the left child. -/
theorem stepLeft (saved : InsertSaved p fs r m heap) (regs : InsertRegs h r u) (u3 : u 3 = x)
    (u12 : u 12 = x + 32#64) (own : Owned (reads p) (writes p) 8 (x, 72))
    (stop : ∀ w g, w 2 = 1#64 → w 3 = x → w 12 = x + 32#64 → InsertRegs h r w →
      readLE heap (x + 16#64) 8 = 0#64 →
      Leads p lib ⟨coreAMD64SetInsertBase + 146#64, w, g, heap, fs⟩ post)
    (go : ∀ w g, w 3 = readLE heap (x + 16#64) 8 → InsertRegs h r w →
      readLE heap (x + 16#64) 8 ≠ 0#64 →
      Leads p lib ⟨coreAMD64SetInsertBase + 91#64, w, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64SetInsertBase + 74#64, u, g, heap, fs⟩ post := by
  obtain ⟨u4, u5, u13, u14, df⟩ := regs
  have code' := saved.code .setInsert
  x_run code' 91 146
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine stop _ _ ?_ ?_ ?_ ?_ yes
    case refine_4 => constructor <;> x_fact
    all_goals x_fact
  · x_run code' 91 146
    refine go _ _ ?_ ?_ no
    · x_fact
    · constructor <;> x_fact

set_option maxRecDepth 65536 in
/-- The step to the right child. -/
theorem stepRight (saved : InsertSaved p fs r m heap) (regs : InsertRegs h r u) (u3 : u 3 = x)
    (u12 : u 12 = x + 32#64) (own : Owned (reads p) (writes p) 8 (x, 72))
    (stop : ∀ w g, w 2 = 0#64 → w 3 = x → w 12 = x + 32#64 → InsertRegs h r w →
      readLE heap (x + 24#64) 8 = 0#64 →
      Leads p lib ⟨coreAMD64SetInsertBase + 146#64, w, g, heap, fs⟩ post)
    (go : ∀ w g, w 3 = readLE heap (x + 24#64) 8 → InsertRegs h r w →
      readLE heap (x + 24#64) 8 ≠ 0#64 →
      Leads p lib ⟨coreAMD64SetInsertBase + 91#64, w, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64SetInsertBase + 135#64, u, g, heap, fs⟩ post := by
  obtain ⟨u4, u5, u13, u14, df⟩ := regs
  have code' := saved.code .setInsert
  x_run code' 91 146
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine stop _ _ ?_ ?_ ?_ ?_ yes
    case refine_4 => constructor <;> x_fact
    all_goals x_fact
  · x_run code' 91 146
    refine go _ _ ?_ ?_ no
    · x_fact
    · constructor <;> x_fact

set_option maxRecDepth 65536 in
/-- The walk from the node `x`. -/
theorem leads_descend (host : Host p lib fs) (cover : SetCover p lib H)
    (site : InsertSite p H h t key k R c r m1 m)
    (walk : Walking p H fs h t key k r m1 m u heap) (split : Split t key k xs s.list ys)
    (tree : Planted heap s x q) (u3 : u 3 = x) (some : x ≠ 0#64) :
    Leads p lib ⟨coreAMD64SetInsertBase + 91#64, u, g, heap, fs⟩
      (Reached (coreAMD64SetInsertBase + 146#64) fs (Descended p H fs h t key k r m1 m)) := by
  induction s generalizing u g heap x q xs ys with
  | leaf => exact absurd tree some
  | node red l a s left right =>
    obtain ⟨rfl, _, _, _, one, two⟩ := tree
    have mem : x ∈ t.list := by simp [split.order, Shape.list]
    have walk' := walk
    obtain ⟨saved, ⟨u4, u5, u13, u14, df⟩, step, later, set, holds⟩ := walk'
    have code' := saved.code .setInsert
    have ⟨guard, guardFixed, keep, _, _⟩ := host
    have stack := site.stack
    have stackTaken := site.stackTaken
    have given := site.given
    have own : Owned (reads p) (writes p) 8 (x, 72) := set.own x mem
    have gap := set.gap stackTaken mem
    have hash := set.holds x mem
    have shown : Shown (reads p) 4 (r 6, 36) := given.shown
    have fixed : Fixed (writes p) (r 6, 36) := given.fixed
    x_run code'
    x_call (leads_order (n := 32) (al := 4) (be := 8) cover.orders) with q out changes order
    have changes : Changes [(r 4 - 4184#64, 4112)] heap out := by region
    have order := order_pushed order (by region) (by region)
    have inLeft (y : Word) (inside : y ∈ l.list) : y ∈ t.list := by
      simp [split.order, Shape.list, inside]
    have inRight (y : Word) (inside : y ∈ s.list) : y ∈ t.list := by
      simp [split.order, Shape.list, inside]
    have one := walk.child site changes mem (.inl rfl) inLeft one
    have two := walk.child site changes mem (.inr rfl) inRight two
    have walk := walk.call host site (w := q) (by constructor <;> x_fact) changes
    have order1 := order_less order holds.txid hash.txid k.txid.length_val (key x).txid.length_val
    rw [signed_toInt] at order1
    x_run code' 74 135
    have goLeft {w : Nat → Word} {g : Flags} {fin : Memory}
        (walk : Walking p H fs h t key k r m1 m w fin) (w3 : w 3 = x) (w12 : w 12 = x + 32#64)
        (one : Planted fin l (readLE fin (x + 16#64) 8) x) (less : keyOf k < keyOf (key x)) :
        Leads p lib ⟨coreAMD64SetInsertBase + 74#64, w, g, fin, fs⟩
        (Reached (coreAMD64SetInsertBase + 146#64) fs (Descended p H fs h t key k r m1 m)) := by
      have next := split.left set.sorted less
      refine stepLeft walk.saved walk.regs w3 w12 own (fun v _ v2 v3 v12 regs zero => ?_)
        fun v _ v3 regs some => left { walk with regs := regs } next one v3 some
      rw [zero] at one
      rw [one.empty] at next
      have done : Descended p H fs h t key k r m1 m v fin := ⟨{ walk with regs := regs },
        v12.trans (by rw [v3]), xs, _, next, .inl ⟨v2, by rw [v3]; rfl, by rwa [v3]⟩⟩
      exact reached done
    have goRight {w : Nat → Word} {g : Flags} {fin : Memory}
        (walk : Walking p H fs h t key k r m1 m w fin) (w3 : w 3 = x) (w12 : w 12 = x + 32#64)
        (two : Planted fin s (readLE fin (x + 24#64) 8) x) (more : ¬keyOf k < keyOf (key x)) :
        Leads p lib ⟨coreAMD64SetInsertBase + 135#64, w, g, fin, fs⟩
        (Reached (coreAMD64SetInsertBase + 146#64) fs (Descended p H fs h t key k r m1 m)) := by
      have next := split.right set.sorted more
      refine stepRight walk.saved walk.regs w3 w12 own (fun v _ v2 v3 v12 regs zero => ?_)
        fun v _ v3 regs some => right { walk with regs := regs } next two v3 some
      rw [zero] at two
      rw [two.empty] at next
      have done : Descended p H fs h t key k r m1 m v fin := ⟨{ walk with regs := regs },
        v12.trans (by rw [v3]), _, ys, next, .inr ⟨v2, by rw [v3]; simp, by rwa [v3]⟩⟩
      exact reached done
    refine leads_branch (fun less => ?_) fun noLess => ?_
    · exact goLeft walk (by x_fact) (by x_fact) one (keyOf_less.mpr (.inl (order1.mp less)))
    have here := walk.holds
    have node := walk.set.holds x mem
    have code' := walk.saved.code .setInsert
    x_run code' 74 135
    x_call (leads_order (n := 32) (al := 8) (be := 4) cover.orders) with q fin changes back
    have changes : Changes [(r 4 - 4184#64, 4112)] out fin := by region
    have back := order_pushed back (by region) (by region)
    have two := walk.child site changes mem (.inr rfl) inRight two
    have one := walk.child site changes mem (.inl rfl) inLeft one
    have walk := walk.call host site (w := q) (by constructor <;> x_fact) changes
    have order2 := order_less back node.txid here.txid (key x).txid.length_val k.txid.length_val
    have code' := walk.saved.code .setInsert
    x_run code' 74 135
    refine leads_branch (fun noMore => ?_) fun more => ?_
    rotate_left
    · refine goRight walk (by x_fact) (by x_fact) two fun less => ?_
      rw [not_le, ← signed_toInt] at more
      exact absurd (keyOf_less.mpr (.inl (order2.mp more))) (lt_asymm less)
    have same : k.txid = (key x).txid := by
      rw [← signed_toInt] at noLess noMore
      exact hashes_equal holds.txid hash.txid here.txid node.txid order back noLess noMore.not_gt
    have mine := holds.vout
    have other : readLE heap (x + 64#64) 4 = (key x).vout.toBitVec.setWidth 64 := by
      have := hash.vout
      rwa [BitVec.add_assoc] at this
    x_run code' 74 135
    have noSmaller (le : ¬k.vout.toNat < (key x).vout.toNat) : ¬keyOf k < keyOf (key x) :=
      fun less => (keyOf_less.mp less).elim (fun less => noLess (order1.mpr less))
        fun both => le both.2
    have walk (v : Word) : Walking p H fs h t key k r m1 m (put q 0 v) fin :=
      { walk with regs := walk.regs.other (by decide) }
    refine leads_branch (fun yes => ?_) fun no => ?_
    · refine goRight (walk _) (by x_fact) (by x_fact) two (noSmaller fun less => ?_)
      exact absurd (congrArg BitVec.toNat yes) less.ne
    · x_run code' 74 135
      refine leads_branch (fun le => ?_) fun more => ?_
      · exact goRight (walk _) (by x_fact) (by x_fact) two (noSmaller (Nat.not_lt.mpr le))
      · exact goLeft (walk _) (by x_fact) (by x_fact) one
          (keyOf_less.mpr (.inr ⟨same, Nat.not_le.mp more⟩))

end BtcLean.Impl.ISA.X86.Chain
