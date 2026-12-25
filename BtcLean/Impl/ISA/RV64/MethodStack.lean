import BtcLean.Impl.ISA.ScriptStack
import BtcLean.Impl.ISA.RV64.MethodStage

/-!
  # A stack method and the items of its stack on RV64

  The stack methods of btcd get the address of a stack object. This module
  follows such a routine from call to call together with the items that the
  object holds.

  Checked claims:
  * Steps that change only the frame keep the items.
  * The four stores of a push add the item. The array has a free slot, so the
    routine does not ask for a larger one.
  * At the return the caller sees changes only in the length, in the array and
    in the argument slots.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The routine between two calls, while the stack object at `stk` holds the
items. The routine may change the ranges `rs`, and the object is among them. -/
structure StackStage (p : Permissions) (H : GoHeap) (L : Layout) (rs : List (Word × Nat))
    (sp g : Word) (depth : Nat) (I : Word → Prop) (start first : Memory) (stk main : Word)
    (slots : Nat) (l : Fields) (cost : Nat) (xs : List Item) (m : Memory) : Prop where
  /-- The frame and the changes since the entry. -/
  stage : Stage p H L rs sp g depth I start first l cost m
  /-- The object may be changed. -/
  owned : Owned p H ⟨sp, depth, L.top⟩ I stk main slots m
  /-- The items. -/
  holds : Holds m stk main slots xs
  /-- The caller expects changes of the object. -/
  mine : ∀ r ∈ ranges stk main slots, r ∈ rs

variable {p : Permissions} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g stk main a v pc base o : Word} {depth d slots cost more n : Nat} {I : Word → Prop}
  {start first m q heap : Memory} {l l' : Fields} {xs ys : List Item} {x : Item}
  {code : Array (BitVec 8)} {r : Nat → Word} {post : State → Prop} {s : State}

/-- A multiple of eight bytes after an aligned address. -/
theorem lined_add {a : Word} {off : Nat} (one : a.toNat % 8 = 0) (two : off % 8 = 0) :
    (a + word off).toNat % 8 = 0 := by
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

namespace StackStage

/-- Steps that change only the frame. -/
theorem turn (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (k : Kept p H L sp g depth I start m l' more heap) :
    StackStage p H L rs sp g depth I start first stk main slots l' (cost + more) xs heap where
  stage := b.stage.turn k
  owned := b.owned.after k.effect.grown
  holds := b.holds.after b.owned k.effect (k.clear b.owned.source) (k.clear (b.owned.used b.holds))
  mine := b.mine

/-- Some known words are no longer needed. -/
theorem forget (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (sub : ∀ q ∈ l', q ∈ l) :
    StackStage p H L rs sp g depth I start first stk main slots l' cost xs m :=
  { b with stage := b.stage.forget sub }

/-- The frame of a routine from its entry to its return. -/
theorem place (e : GoEnter p H depth (8 + L.args) base code I start s)
    (deep : L.frame + d ≤ depth) (even : L.frame % 8 = 0)
    (owned : Owned p H ⟨s.regs 2, depth, 8 + L.args⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs) :
    ∃ sp, s.regs 2 - word L.frame = sp ∧ Runs base (sp + word L.frame) (s.regs 27) s ∧
      StackStage p H L (ranges stk main slots) sp (s.regs 27) d I start s.mem stk main slots
        [] 0 xs s.mem ∧
      ∀ {l : Fields} {cost : Nat} {t : State},
        Stage p H L (ranges stk main slots) sp (s.regs 27) d I start s.mem l cost t.mem →
        Runs (s.regs 1) (sp + word L.frame) (s.regs 27) t →
        Back s t ∧ GoSpent H (s.regs 2)
          (ranges stk main slots ++ [(s.regs 2 + 8, L.args)]) cost s.mem t.mem := by
  obtain ⟨sp, rfl, run, b, close⟩ := Stage.place (rs := ranges stk main slots) e deep even
  exact ⟨_, rfl, run, ⟨b, owned.callee (k := L.frame) e.frame deep
    (by unfold Layout.top; dsimp only; omega), holds, fun _ mem => mem⟩, close⟩

end StackStage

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
