import BtcLean.Impl.ISA.ScriptStack
import BtcLean.Impl.ISA.RV64.MethodStage

/-!
  # A stack method and the items of its stack on RV64

  The stack methods of btcd get the address of a stack object. This module
  follows such a routine from call to call together with the items that the
  object holds.

  Checked claims:
  * Steps that change only the frame keep the items.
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

end BtcLean.Impl.ISA.RV64.Method
