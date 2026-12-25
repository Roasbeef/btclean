import BtcLean.Impl.ISA.ScriptStack
import BtcLean.Impl.ISA.X86.GoStage

/-!
  # A Go routine that works on a script stack on x86-64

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

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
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
  {sp g stk main a v pc base fs o : Word} {depth d slots cost more n : Nat} {I : Word → Prop}
  {start first m q heap : Memory} {l l' : Fields} {xs ys : List Item} {x : Item}
  {code : Array (BitVec 8)} {r : Nat → Word} {f : Flags} {post : State → Prop} {s : State}

/-- A store to a part of a record that the routine may write. -/
theorem Stage.poke (user : Canonical p) (b : Stage p H L rs sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (own : GoOwned p H ⟨sp, depth, L.top⟩ I o n m)
    (cover : ∃ r ∈ rs, Inside (o, n) r) (j k : Nat) (at_ : a = o + word j) (fits : j + k ≤ n)
    (run : ∀ q, q = storeLE k m a v → Stage p H L rs sp g depth I start first l cost q →
      GoEffect p writerAssert H sp [(o, n)] 0 m q → Mapped base code q →
      CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable a k ∧ CheckedArrives p ⟨pc, r, f, storeLE k m a v, fs⟩ post := by
  have wide := b.widen (qs := (o, n) :: rs) fun _ mem => List.mem_cons_of_mem _ mem
  refine wide.store user text own (.head _) j k at_ fits fun q eq b e text => run q eq ?_ e text
  refine ⟨b.kept, b.effect.mono fun r mem => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨q, one, inner⟩ := cover
      exact ⟨q, List.mem_append_left _ one, inner⟩
    exact ⟨r, List.mem_append_left _ mem, .refl r⟩
  exact ⟨r, List.mem_append_right _ mem, .refl r⟩

namespace StackStage

/-- Steps that change only the frame. -/
theorem turn (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (k : Kept p H L sp g depth I start m l' more heap) :
    StackStage p H L rs sp g depth I start first stk main slots l' (cost + more) xs heap where
  stage := b.stage.turn k
  owned := b.owned.after k.effect.grown
  holds := b.holds.after b.owned k.effect.spent (k.clear b.owned.source) (k.clear (b.owned.used b.holds))
  mine := b.mine

/-- Some known words are no longer needed. -/
theorem forget (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (sub : ∀ q ∈ l', q ∈ l) :
    StackStage p H L rs sp g depth I start first stk main slots l' cost xs m :=
  { b with stage := b.stage.forget sub }

/-- The frame of a routine from its entry to its return. -/
theorem place (e : GoEnter p H depth (8 + L.args) base code I start s)
    (deep : L.frame + d ≤ depth) (even : L.frame % 8 = 0)
    (owned : Owned p H ⟨s.regs 4, depth, 8 + L.args⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs) :
    ∃ sp, s.regs 4 - word L.frame = sp ∧ Runs base (sp + word L.frame) (s.regs 14) s ∧
      StackStage p H L (ranges stk main slots) sp (s.regs 14) d I start s.mem stk main slots
        [(L.frame, 8, readLE s.mem (s.regs 4) 8)] 0 xs s.mem ∧
      ∀ {l : Fields} {cost : Nat} {t : State},
        Stage p H L (ranges stk main slots) sp (s.regs 14) d I start s.mem l cost t.mem →
        Runs (readLE s.mem (s.regs 4) 8) (sp + word (L.frame + 8)) (s.regs 14) t →
        Back s t ∧ GoEffect p writerAssert H (s.regs 4)
          (ranges stk main slots ++ [(s.regs 4 + 8, L.args)]) cost s.mem t.mem := by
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
  effect : GoEffect p writerAssert H sp [(stk + 8, 8), (slot main xs.length, 24)] 0 m q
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

/-- A push stores the new length first. -/
theorem pushCount (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (user : Canonical p) (text : Linked p I start (base, code)) (x : Item) (at_ : a = stk + 8)
    (value : v = word (xs.length + 1))
    (run : ∀ q, Pushing p H L rs sp g depth I start first stk main l cost xs x 0 m q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable a 8 ∧ CheckedArrives p ⟨pc, r, f, storeLE 8 m a v, fs⟩ post := by
  subst at_ value
  refine b.stage.poke user text b.owned.count ⟨_, b.mine _ (.head _), .refl _⟩ 0 8
    (BitVec.add_zero _).symm (by decide) fun q eq next e text => run q ⟨next, ?_, ?_, ?_, ?_⟩ text
  · exact e.mono fun r mem => ⟨r, by simp_all, .refl r⟩
  · rw [eq]
    exact Scan.read_eight _ _ _
  all_goals exact fun no => absurd no (by decide)

/-- The second store writes the length of the item. -/
theorem pushSize (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (w : Pushing p H L rs sp g depth I start first stk main l cost xs x 0 m q)
    (free : xs.length < slots) (user : Canonical p) (text : Linked p I start (base, code))
    (at_ : a = slot main xs.length + word 8) (value : v = word x.bytes.length)
    (run : ∀ q, Pushing p H L rs sp g depth I start first stk main l cost xs x 1 m q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable a 8 ∧ CheckedArrives p ⟨pc, r, f, storeLE 8 q a v, fs⟩ post := by
  subst value
  have own := (b.owned.slot free).after w.effect.grown
  refine w.stage.poke user text own (b.cover free) 8 8 at_ (by decide) fun q' eq next e text =>
    run q' ⟨next, ?_, ?_, fun _ => ?_, fun no => absurd no (by decide)⟩ text
  · simpa using w.effect.trans (e.mono fun r mem => ⟨r, by simp_all, .refl r⟩)
  · exact (e.read (b.owned.count.after w.effect.grown).safe (.single
      ((b.owned.away xs.length 1 free).flip.field 8 8 (by decide)))).trans w.count
  rw [eq, at_]
  exact Scan.read_eight _ _ _

/-- The third store writes the capacity of the item. -/
theorem pushRoom (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (w : Pushing p H L rs sp g depth I start first stk main l cost xs x 1 m q)
    (free : xs.length < slots) (user : Canonical p) (text : Linked p I start (base, code))
    (at_ : a = slot main xs.length + word 16) (value : v = word x.cap)
    (run : ∀ q, Pushing p H L rs sp g depth I start first stk main l cost xs x 2 m q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable a 8 ∧ CheckedArrives p ⟨pc, r, f, storeLE 8 q a v, fs⟩ post := by
  subst value
  have own := (b.owned.slot free).after w.effect.grown
  refine w.stage.poke user text own (b.cover free) 16 8 at_ (by decide) fun q' eq next e text =>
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
    (free : xs.length < slots) (user : Canonical p) (text : Linked p I start (base, code))
    (at_ : a = slot main xs.length + word 0) (value : v = x.ptr)
    (run : ∀ q, StackStage p H L rs sp g depth I start first stk main slots l cost (x :: xs) q →
      GoEffect p writerAssert H sp [(stk + 8, 8), (slot main xs.length, 24)] 0 m q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable a 8 ∧ CheckedArrives p ⟨pc, r, f, storeLE 8 q a v, fs⟩ post := by
  subst value
  have own := (b.owned.slot free).after w.effect.grown
  refine w.stage.poke user text own (b.cover free) 0 8 at_ (by decide) fun q' eq next e text => ?_
  have total : GoEffect p writerAssert H sp [(stk + 8, 8), (slot main xs.length, 24)] 0 m q' := by
    simpa using w.effect.trans (e.mono fun r mem => ⟨r, by simp_all, .refl r⟩)
  refine run q' ⟨next, b.owned.after total.grown, b.holds.push b.owned total.spent ?_ ⟨?_, ?_, ?_⟩ free,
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

end BtcLean.Impl.ISA.X86
