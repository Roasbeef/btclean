import BtcLean.Impl.ISA.RV64.MethodStack

/-!
  # The push of an item in a Go routine on RV64

  The compiler writes a push as four stores: the new length of the stack, and
  the length, the capacity and the address of the item. Go writes the address
  last, because the write barrier comes before it.

  Checked claim: the four stores add the item. The array has a free slot, so the
  routine does not ask for a larger one.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g stk main a v pc base o : Word} {depth d slots cost more n : Nat} {I : Word → Prop}
  {start first m q heap : Memory} {l l' : Fields} {xs ys : List Item} {x : Item}
  {code : Array (BitVec 8)} {r : Nat → Word} {post : State → Prop} {s : State}

/-- The routine has written some of the four words of a push. The number
`done` counts the words of the record. -/
structure Pushing (p : Permissions) (H : GoHeap) (L : Layout) (rs : List (Word × Nat))
    (sp g : Word) (depth : Nat) (I : Word → Prop) (start first : Memory) (stk main : Word)
    (l : Fields) (cost : Nat) (xs : List Item) (x : Item) (done : Nat) (m q : Memory) : Prop where
  /-- The frame and the changes since the entry. -/
  stage : Stage p H L rs sp g depth I start first l cost q
  /-- The changes since the start of the push. -/
  effect : GoSpent H sp [(stk + 8, 8), (slot main xs.length, 24)] 0 m q
  /-- The new length. -/
  count : readLE q (stk + 8) 8 = word (xs.length + 1)
  /-- The length of the item. -/
  size : 1 ≤ done → readLE q (slot main xs.length + word 8) 8 = word x.bytes.length
  /-- The capacity of the item. -/
  room : 2 ≤ done → readLE q (slot main xs.length + word 16) 8 = word x.cap

namespace StackStage

/-- The slot of the next item is a part of the array. -/
theorem cover (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (free : xs.length < slots) : ∃ r ∈ rs, Inside (slot main xs.length, 24) r :=
  ⟨_, b.mine _ (.tail _ (.head _)), 24 * xs.length, rfl, by dsimp only; omega⟩

/-- The slots are aligned. -/
theorem _root_.BtcLean.Impl.ISA.ScriptStack.Owned.even {a : StackArea}
    (b : Owned p H a I stk main slots m) (d : Nat) : (slot main d).toNat % 8 = 0 :=
  lined_add b.lined.2 (by omega)

/-- A push stores the new length first. -/
theorem pushCount (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (text : Linked p I start (base, code)) (x : Item) (at_ : a = stk + 8)
    (value : v = word (xs.length + 1))
    (run : ∀ q, Pushing p H L rs sp g depth I start first stk main l cost xs x 0 m q →
      Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable a 8 ∧ CheckedArrives p ⟨pc, r, storeLE 8 m a v⟩ post := by
  subst at_ value
  refine b.stage.poke text b.owned.count ⟨_, b.mine _ (.head _), .refl _⟩ 0
    (BitVec.add_zero _).symm (by decide) (lined_add b.owned.lined.1 (by decide))
    fun q eq next e text => run q ⟨next, ?_, ?_, ?_, ?_⟩ text
  · exact e.mono fun r mem => ⟨r, by simp_all, .refl r⟩
  · rw [eq]
    exact Scan.read_eight _ _ _
  all_goals exact fun no => absurd no (by decide)

/-- The second store writes the length of the item. -/
theorem pushSize (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (w : Pushing p H L rs sp g depth I start first stk main l cost xs x 0 m q)
    (free : xs.length < slots) (text : Linked p I start (base, code))
    (at_ : a = slot main xs.length + word 8) (value : v = word x.bytes.length)
    (run : ∀ q, Pushing p H L rs sp g depth I start first stk main l cost xs x 1 m q →
      Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable a 8 ∧ CheckedArrives p ⟨pc, r, storeLE 8 q a v⟩ post := by
  subst value
  have own := (b.owned.slot free).after w.effect.grown
  refine w.stage.poke text own (b.cover free) 8 at_ (by decide)
    (at_ ▸ lined_add (b.owned.even _) (by decide)) fun q' eq next e text =>
    run q' ⟨next, ?_, ?_, fun _ => ?_, fun no => absurd no (by decide)⟩ text
  · simpa using w.effect.trans (e.mono fun r mem => ⟨r, by simp_all, .refl r⟩)
  · exact (e.read (b.owned.count.after w.effect.grown).safe (.single
      ((b.owned.away xs.length 1 free).flip.field 8 8 (by decide)))).trans w.count
  rw [eq, at_]
  exact Scan.read_eight _ _ _

/-- The third store writes the capacity of the item. -/
theorem pushRoom (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (w : Pushing p H L rs sp g depth I start first stk main l cost xs x 1 m q)
    (free : xs.length < slots) (text : Linked p I start (base, code))
    (at_ : a = slot main xs.length + word 16) (value : v = word x.cap)
    (run : ∀ q, Pushing p H L rs sp g depth I start first stk main l cost xs x 2 m q →
      Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable a 8 ∧ CheckedArrives p ⟨pc, r, storeLE 8 q a v⟩ post := by
  subst value
  have own := (b.owned.slot free).after w.effect.grown
  refine w.stage.poke text own (b.cover free) 16 at_ (by decide)
    (at_ ▸ lined_add (b.owned.even _) (by decide)) fun q' eq next e text =>
    run q' ⟨next, ?_, ?_, fun _ => ?_, fun _ => ?_⟩ text
  · simpa using w.effect.trans (e.mono fun r mem => ⟨r, by simp_all, .refl r⟩)
  · exact (e.read (b.owned.count.after w.effect.grown).safe (.single
      ((b.owned.away xs.length 1 free).flip.field 8 8 (by decide)))).trans w.count
  · rw [eq, at_, (ScriptStack.parts_apart _ (.inl (by decide)) (by decide)).read_store]
    exact w.size le_rfl
  rw [eq, at_]
  exact Scan.read_eight _ _ _

/-- The last store writes the address of the item. Then the stack holds it. -/
theorem pushAddress (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (w : Pushing p H L rs sp g depth I start first stk main l cost xs x 2 m q)
    (free : xs.length < slots) (text : Linked p I start (base, code))
    (at_ : a = slot main xs.length + word 0) (value : v = x.ptr)
    (run : ∀ q, StackStage p H L rs sp g depth I start first stk main slots l cost (x :: xs) q →
      GoSpent H sp [(stk + 8, 8), (slot main xs.length, 24)] 0 m q →
      Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable a 8 ∧ CheckedArrives p ⟨pc, r, storeLE 8 q a v⟩ post := by
  subst value
  have own := (b.owned.slot free).after w.effect.grown
  refine w.stage.poke text own (b.cover free) 0 at_ (by decide)
    (at_ ▸ lined_add (b.owned.even _) (by decide)) fun q' eq next e text => ?_
  have total : GoSpent H sp [(stk + 8, 8), (slot main xs.length, 24)] 0 m q' := by
    simpa using w.effect.trans (e.mono fun r mem => ⟨r, by simp_all, .refl r⟩)
  refine run q' ⟨next, b.owned.after total.grown, b.holds.push b.owned total ?_ ⟨?_, ?_, ?_⟩ free,
    b.mine⟩ total text
  · exact (e.read (b.owned.count.after w.effect.grown).safe (.single
      ((b.owned.away xs.length 1 free).flip.field 8 8 (by decide)))).trans w.count
  · rw [eq, at_]
    exact Scan.read_eight _ _ _
  · rw [eq, at_]
    exact ((ScriptStack.parts_apart _ (.inr (by decide)) (by decide)).read_store _ _).trans
      (w.size (by decide))
  rw [eq, at_]
  exact ((ScriptStack.parts_apart _ (.inr (by decide)) (by decide)).read_store _ _).trans
    (w.room le_rfl)

end StackStage

end BtcLean.Impl.ISA.RV64.Method
