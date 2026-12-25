import BtcLean.Impl.ISA.LoopKept
import BtcLean.Impl.ISA.X86.StackStage

/-!
  # New bytes as inputs of the next call on x86-64

  OP_EQUALVERIFY pushes a new item and then calls a function that reads it. The
  contract of that function asks for the bytes of all items as inputs.

  Checked claim: bytes that were allocated since the entry can join the inputs,
  and the current memory then serves as the one at the entry.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop (owned_joined)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)

/-- The bytes `J` are new since the entry, and the stack may hold them. -/
theorem StackStage.adopt {p : Permissions} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
    {sp g stk main : Word} {depth slots cost cost' : Nat} {I J : Word → Prop}
    {start first m : Memory} {l l' : Fields} {xs ys : List Item}
    (b' : StackStage p H L rs sp g depth I start first stk main slots l' cost' ys first)
    (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (new : ∀ y, J y → H.live m y ∧ ¬H.live first y) :
    StackStage p H L rs sp g depth (fun y => I y ∨ J y) m m stk main slots l 0 xs m where
  stage := by
    have f := b'.stage.kept.frame
    exact ⟨{
      frame := b.stage.kept.frame.rebase.protect
        (fun y mine => f.used.free_off f.held (new y mine).2)
        fun y mine => GoHeap.fresh_safe f.used.whole (new y mine).2 (new y mine).1
      effect := .refl
      holds := b.stage.kept.holds
      inside := b.stage.kept.inside }, .refl⟩
  owned := { b.owned with
    count := owned_joined b'.owned.count b.stage.effect.grown fun y mine => (new y mine).2
    array := owned_joined b'.owned.array b.stage.effect.grown fun y mine => (new y mine).2 }
  holds := b.holds
  mine := b.mine

end BtcLean.Impl.ISA.X86
