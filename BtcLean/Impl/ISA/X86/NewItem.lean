import BtcLean.Impl.ISA.HandlerStage
import BtcLean.Impl.ISA.LoopKept
import BtcLean.Impl.ISA.X86.StackCall

/-!
  # Items with new bytes on a script stack on x86-64

  An opcode such as OP_ADD or OP_SHA256 pushes an item whose bytes lie in a
  buffer that the opcode has just allocated.

  Checked claims:
  * Such a buffer keeps its contents while the routine changes its frame and the
    script stack.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.ScriptStack (Holds ranges)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The bytes of the item were allocated since the memory `m`. -/
def NewItem (p : Permissions) (H : GoHeap) (x : Item) (m heap : Memory) : Prop :=
  ∃ J : Word → Prop, (∀ y, J y → H.live heap y ∧ ¬H.live m y) ∧ x.At p J heap

/-- The stack has one more item on top, and its bytes are new. -/
def PushOutcome (p : Permissions) (H : GoHeap) (stk main : Word) (slots : Nat) (xs : List Item)
    (bytes : List UInt8) (m heap : Memory) : Prop :=
  ∃ x : Item, x.bytes = bytes ∧ NewItem p H x m heap ∧ Holds heap stk main slots (x :: xs)

variable {p : Permissions} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g stk main y : Word} {depth slots cost more : Nat} {I : Word → Prop}
  {start first m heap : Memory} {l : Fields} {xs : List Item} {x : Item}

/-- The current memory can serve as the one at the entry. -/
theorem StackStage.rebase
    (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m) :
    StackStage p H L rs sp g depth I start m stk main slots l 0 xs m :=
  { b with stage := b.stage.rebase }

/-- Changes of the frame and of the stack spare the bytes that were free at the
entry. -/
theorem StackStage.spares
    (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs first)
    (e : GoEffect p writerAssert H sp (ranges stk main slots ++ L.area sp) more m heap)
    (live : H.live m y) (free : ¬H.live first y) : heap y = m y := by
  have f := b.stage.kept.frame
  have off := f.used.free_off f.held free
  refine e.kept y (GoHeap.fresh_safe f.used.whole free live) fun r mem => ?_
  simp only [ranges, Layout.area, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact b.owned.count.clear free
  · exact b.owned.array.clear free
  · exact f.held.off_base off (show L.frame ≤ L.top by unfold Layout.top; omega)
  exact f.held.off_high off (show L.frame + 8 + L.args ≤ L.top from le_rfl)

/-- A new item stays a new item. -/
theorem NewItem.after (h : NewItem p H x first m)
    (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs first)
    (e : GoEffect p writerAssert H sp (ranges stk main slots ++ L.area sp) more m heap) :
    NewItem p H x first heap := by
  obtain ⟨J, new, at_⟩ := h
  exact ⟨J, fun y mine => ⟨e.grown.live y (new y mine).1, (new y mine).2⟩,
    Loop.item_kept at_ fun y mine => ⟨mine, b.spares e (new y mine).1 (new y mine).2⟩⟩

/-- The bytes of the item were already new before some earlier steps. -/
theorem NewItem.before (h : NewItem p H x m heap) (grown : H.Grown cost first m) :
    NewItem p H x first heap := by
  obtain ⟨J, new, at_⟩ := h
  exact ⟨J, fun y mine => ⟨(new y mine).1, fun old => (new y mine).2 (grown.live y old)⟩, at_⟩

/-- An item without bytes. -/
theorem NewItem.empty (m heap : Memory) : NewItem p H ⟨0, 0, []⟩ m heap :=
  ⟨fun _ => False, nofun, ⟨by simp, nofun⟩, nofun, by simp, by simp, by simp⟩

/-- An item in a buffer that the routine has allocated. -/
theorem NewItem.buffer {buf : Word} {n : Nat} {bytes : List UInt8}
    (own : GoOwned p H ⟨sp, depth, L.top⟩ I buf n m)
    (free : ∀ i, i < n → ¬H.live first (buf + word i)) (stored : RV64.Deletion.Stored buf bytes m)
    (short : bytes.length ≤ 520) (fits : bytes.length ≤ n) (small : n < 2 ^ 63) :
    NewItem p H ⟨buf, n, bytes⟩ first m := by
  refine ⟨fun y => (y - buf).toNat < n, fun y inside => ?_, ⟨?_, fun i lt => ⟨?_, ?_⟩⟩, stored,
    short, fits, small⟩
  · have at_ : buf + BitVec.ofNat 64 (y - buf).toNat = y := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have one := (own.safe.2 _ inside).live
    have two := free _ inside
    rw [word] at two
    rw [at_] at one two
    exact ⟨one, two⟩
  · have := own.read.1
    dsimp only
    omega
  · exact own.read.2 i (by dsimp only at lt; omega)
  dsimp only at lt ⊢
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.X86
