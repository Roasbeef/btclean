import BtcLean.Impl.ISA.ScriptStackBody
import BtcLean.Impl.ISA.RV64.MethodCopy
import BtcLean.Impl.ISA.RV64.MethodPushing

/-!
  # A stack method that removes an item on RV64

  This module follows the routine while the length in the stack object does not
  match the items in the array.

  Checked claims:
  * A store to the length keeps the records, and the right length completes the
    stack.
  * The runtime's copy of slice records removes one item from the array.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (Owned Body ranges)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The routine between two calls, while the array of the stack object at `stk`
holds the items and the length may differ. -/
structure StackBody (p : Permissions) (H : GoHeap) (L : Layout) (rs : List (Word × Nat))
    (sp g : Word) (depth : Nat) (I : Word → Prop) (start first : Memory) (stk main : Word)
    (slots : Nat) (l : Fields) (cost : Nat) (xs : List Item) (m : Memory) : Prop where
  /-- The frame and the changes since the entry. -/
  stage : Stage p H L rs sp g depth I start first l cost m
  /-- The object may be changed. -/
  owned : Owned p H ⟨sp, depth, L.top⟩ I stk main slots m
  /-- The items. -/
  body : Body m stk main slots xs
  /-- The caller expects changes of the object. -/
  mine : ∀ r ∈ ranges stk main slots, r ∈ rs

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g stk main a v pc base ret : Word} {depth slots cost more nd ns : Nat} {I : Word → Prop}
  {start first m heap : Memory} {l l' : Fields} {xs hi lo : List Item} {x : Item}
  {code : Array (BitVec 8)} {r : Nat → Word} {post : State → Prop} {u : State}

/-- A stack is an array of items. -/
theorem StackStage.body
    (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m) :
    StackBody p H L rs sp g depth I start first stk main slots l cost xs m :=
  ⟨b.stage, b.owned, b.holds.body, b.mine⟩

namespace StackBody

/-- The lower items. -/
theorem rest
    (b : StackBody p H L rs sp g depth I start first stk main slots l cost (hi ++ lo) m) :
    StackBody p H L rs sp g depth I start first stk main slots l cost lo m :=
  ⟨b.stage, b.owned, b.body.rest, b.mine⟩

/-- Steps that change only the frame. -/
theorem turn (b : StackBody p H L rs sp g depth I start first stk main slots l cost xs m)
    (k : Kept p H L sp g depth I start m l' more heap) :
    StackBody p H L rs sp g depth I start first stk main slots l' (cost + more) xs heap := by
  have room := b.body.room
  have items := (b.owned.block 0 xs.length (by omega))
  rw [ScriptStack.slot_zero] at items
  exact {
    stage := b.stage.turn k
    owned := b.owned.after k.effect.grown
    body := b.body.after b.owned k.effect ⟨k.clear b.owned.fixed.1, k.clear b.owned.fixed.2⟩
      (k.clear (.owned items))
    mine := b.mine }

/-- The routine stores some length. -/
theorem wrongCount (b : StackBody p H L rs sp g depth I start first stk main slots l cost xs m)
    (text : Linked p I start (base, code)) (at_ : a = stk + 8)
    (run : ∀ q, readLE q (stk + 8) 8 = v →
      StackBody p H L rs sp g depth I start first stk main slots l cost xs q →
      Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable a 8 ∧ CheckedArrives p ⟨pc, r, storeLE 8 m a v⟩ post := by
  subst at_
  refine b.stage.poke text b.owned.count ⟨_, b.mine _ (.head _), .refl _⟩ 0
    (BitVec.add_zero _).symm (by decide) (lined_add b.owned.lined.1 (by decide))
    fun q eq next e text => run q ?_ ⟨next, ?_, ?_, b.mine⟩ text
  · rw [eq]
    exact Scan.read_eight _ _ _
  · exact b.owned.after e.grown
  exact b.body.count b.owned e

/-- The routine stores the right length. -/
theorem setCount (b : StackBody p H L rs sp g depth I start first stk main slots l cost xs m)
    (text : Linked p I start (base, code)) (at_ : a = stk + 8)
    (value : v = word xs.length)
    (run : ∀ q, StackStage p H L rs sp g depth I start first stk main slots l cost xs q →
      Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable a 8 ∧ CheckedArrives p ⟨pc, r, storeLE 8 m a v⟩ post :=
  b.wrongCount text at_ fun q count next text =>
    run q ⟨next.stage, next.owned, next.body.holds (count.trans value), next.mine⟩ text

/-- The routine calls the runtime to move the records above an item down by one
slot. -/
theorem slide
    (b : StackBody p H L rs sp g depth I start first stk main slots l cost (hi ++ x :: lo) m)
    (at_ : Enters btcdRV64TypedSliceCopyTrampolineBase ret sp g m u)
    (needs : SliceCopy.Needs p lib I start) (deep : 56 ≤ depth) (even : ret &&& ~~~1 = ret)
    (type : u.regs 10 = btcdRV64ByteSliceTypeBase) (dstAt : u.regs 11 = slot main lo.length)
    (srcAt : u.regs 13 = slot main (lo.length + 1)) (dstLen : u.regs 12 = word nd)
    (srcLen : u.regs 14 = word ns) (count : min nd ns = hi.length) (some' : 0 < hi.length)
    (small : nd < 2 ^ 31 ∧ ns < 2 ^ 31) :
    Served p lib (fun t => Runs ret sp g t ∧
      StackBody p H L rs sp g depth I start first stk main slots l cost (hi ++ lo) t.mem) u := by
  have room := b.body.room
  simp only [List.length_append, List.length_cons] at room
  have few := b.owned.small
  have frame := b.stage.kept.frame
  have fits : 8 ≤ L.top := by unfold Layout.top; omega
  refine .block (SliceCopy.jump needs frame rfl at_) fun v ⟨at_, regs⟩ => ?_
  have enter := at_.enter (d := depth) (slots := 8) frame needs.code le_rfl fits even
  have own := b.owned.block lo.length hi.length (by omega)
  have source := Source.owned (b.owned.block (lo.length + 1) hi.length (by omega))
  have ne : slot main (lo.length + 1) ≠ slot main lo.length := by
    rw [slot, slot, word, word]
    bv_omega
  have sp' := at_.run.stack
  have copy := SliceCopy.copy_run enter needs (by omega) ((regs _ (by decide)).trans type)
    ((regs _ (by decide)).trans dstAt) ((regs _ (by decide)).trans srcAt)
    ((regs _ (by decide)).trans dstLen) ((regs _ (by decide)).trans srcLen) count some' small ne
    (by rw [sp', at_.mem]; exact own.enter frame le_rfl fits)
    (by rw [sp', at_.mem]; exact source.enter frame le_rfl fits)
  refine copy.mono fun t ⟨back, e, moved⟩ => ?_
  rw [sp', at_.mem] at e
  rw [at_.mem] at moved
  have cover : Inside (slot main lo.length, 24 * hi.length) (main, 24 * slots) :=
    ⟨24 * lo.length, rfl, by dsimp only; omega⟩
  refine ⟨at_.back back, ?_, b.owned.after e.grown, b.body.close b.owned e moved, b.mine⟩
  exact b.stage.step e (fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, b.mine _ (.tail _ (.head _)), cover⟩) fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact own

end StackBody

end BtcLean.Impl.ISA.RV64.Method
