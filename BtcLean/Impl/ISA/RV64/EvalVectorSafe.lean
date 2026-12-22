import BtcLean.Impl.ISA.RV64.EvalInitialSlots

/-!
  # In-place insertion above optional allocations

  Checked claims:
  * The new slot and all prior headers survive, including every vector with no backing allocation.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open StackItems (Items withItems Contents)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {sp data buf ptr array a : Word}
  {regs : Nat → Word} {m out : Memory} {cap count k : Nat} {bytes : List UInt8} {items : Items}

private theorem outsideVectors (owned : StackItems.Backed live p.readable p.writable items)
    (frame : Span live (sp + -112) 112) :
    during (withItems live items) sp = withItems (during live sp) items := by
  funext x
  apply propext
  constructor
  · rintro ⟨hx | item, safe⟩
    · exact .inl ⟨hx, safe⟩
    exact .inr item
  rintro (hx | ⟨⟨ptr, bytes⟩, member, inside⟩)
  · exact ⟨.inl hx.1, hx.2⟩
  have keep := duringSpan (owned.span member) ((owned.fresh member (Nat.zero_lt_of_lt
    inside)).apart frame).flip
  have same := keep.2 _ inside
  dsimp only at same
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm ptr, BitVec.sub_add_cancel] at same
  exact same

/-- The stack keeps the new item and every prior payload. Allocation
freshness still excludes all live bytes, including allocator saves. -/
theorem appendVector
    (result : Spare.Result (during (withItems live items) sp) regs array buf ptr
      items.length count cap bytes m out)
    (contents : Contents m array items) (owned : StackItems.Backed live p.readable p.writable items)
    (frame : Span live (sp + -112) 112) (stack : Span live (regs 9) 24)
    (away : DisjointRead (sp + -112) 112 (regs 9) 24) (pos : 0 < bytes.length)
    (slots : Heap.Fresh (withItems live items) p.readable p.writable 0 0 array (24 * count))
    (data : Heap.Fresh (withBuffer (withItems live items) array (24 * count))
      p.readable p.writable 0 0 ptr bytes.length) :
    Initial.Entries p live out array count (items ++ [(ptr, bytes)]) := by
  rw [outsideVectors owned frame] at result
  have sub : ∀ x, during live sp x → live x := fun _ h => h.1
  have root := duringSpan stack away
  have retained := (owned.restrict sub).protectedReads (m := m) (out := out) fun a k span gap =>
    result.kept a k span ((gap _ _ root).storeField 8 8 (by decide))
  exact ⟨contents.append result.earlier retained result.top, owned.appendWithArray pos slots data⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
