import BtcLean.Impl.ISA.HandlerStage
import BtcLean.Impl.ISA.MultisigCall
import BtcLean.Impl.ISA.MultisigOperand

/-!
  # A main stack of any depth in btcd's opcodeCheckMultiSig

  The opcode may find fewer items than it needs. It learns that only from the
  callee that cannot pop the next one. This module relates two views of the
  main stack: the list of all items, which the contracts of PopInt and nipN
  use, and the single operands, which the proof of the opcode uses. The layout
  is the same on both architectures.

  Checked claims:
  * Every item of the stack is an operand.
  * While the opcode pops items, the others stay on the stack.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Handler (Ground Items Stage)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I J : Word → Prop}
  {start m : Memory} {cost : Nat}

/-- Fewer inputs. -/
theorem GoFrame.fewer {g : Word} (f : GoFrame p H a g J start m) (sub : ∀ x, I x → J x)
    (guard : Span I (g + 16) 8) : GoFrame p H a g I start m :=
  { f with
    guard := ⟨f.guard.1, f.guard.2.1, guard⟩
    off := fun x mem => f.off x (sub x mem)
    same := fun x mem => f.same x (sub x mem)
    safe := fun x mem => f.safe x (sub x mem) }

namespace Multisig

/-- The fixed values of one call, as the methods of the stack see them. -/
abbrev Call.ground (c : Call) (p : Permissions) (H : GoHeap) (I : Word → Prop) (start : Memory) :
    Ground :=
  ⟨p, H, c.thread, I, start, c.vm, c.main⟩

/-- The items of the main stack at the entry, with the top item first. The set
`I` has the inputs of the script loop, and `J` has the larger set of the
opcode. -/
structure Stock (p : Permissions) (H : GoHeap) (a : StackArea) (I J : Word → Prop) (c : Call)
    (start : Memory) (items : List Item) : Prop where
  /-- The engine and the rows. -/
  stage : Stage (c.ground p H I start) a start
  /-- The items. -/
  loaded : Items (c.ground p H I start) items start
  /-- The limit of the main stack. -/
  few : items.length ≤ 1000
  /-- The opcode treats all inputs of the loop as inputs. -/
  wide : ∀ x, I x → J x
  /-- It treats the rows as inputs too. -/
  rows : Span J c.main (24 * 1000)

variable {c : Call} {x : Item} {front rest items : List Item}

/-- The slot of an operand still holds its slice. -/
theorem Operand.now {main g : Word} {d : Nat} (row : Operand p I main start d x)
    (f : GoFrame p H a g I start m) :
    SliceAt m (StackPush.slot main d) x.ptr (word x.bytes.length) (word x.cap) := by
  obtain ⟨one, two, three⟩ := row.slice
  have own := row.slot.mono fun _ h => h.2
  exact ⟨(f.read (own.field 0 8 (by decide))).trans one,
    (f.read (own.field 8 8 (by decide))).trans two,
    (f.read (own.field 16 8 (by decide))).trans three⟩

/-- An item of the stack is an operand. -/
theorem Stock.operand (h : Stock p H a I J c start (front ++ x :: rest)) :
    Operand p J c.main start rest.length x := by
  have few := h.few
  simp only [List.length_append, List.length_cons] at few
  have span := h.rows.field (24 * rest.length) 24 (by omega)
  have read := h.stage.rows.read.field (24 * rest.length) 24 (by omega)
  have at_ := h.loaded.2.2.2 x (List.mem_append_right _ (.head _))
  exact ⟨by omega, ⟨span.1, fun i hi => ⟨read.2 i hi, span.2 i hi⟩⟩, h.loaded.2.2.1.row,
    ⟨at_.1.mono fun _ seen => ⟨seen.1, h.wide _ seen.2⟩, at_.2⟩⟩

/-- The methods of the stack may run later. -/
theorem Stock.now (h : Stock p H a I J c start items) (f : GoFrame p H a c.thread J start m)
    (grown : H.Grown cost start m) : Stage (c.ground p H I start) a m :=
  { h.stage with
    frame := f.fewer h.wide h.stage.frame.guard.2.2
    depth := h.stage.depth.after grown
    rows := h.stage.rows.after grown }

/-- The items below the popped ones are still on the stack. -/
theorem Stock.below (h : Stock p H a I J c start (front ++ rest))
    (f : GoFrame p H a c.thread J start m) (depth : readLE m (c.vm + 296) 8 = word rest.length) :
    Items (c.ground p H I start) rest m := by
  have few := h.few
  rw [List.length_append] at few
  refine ⟨depth, by omega, h.loaded.2.2.1.below.kept fun off n inner => ?_, fun y mem => ?_⟩
  · exact f.read (h.rows.field off n (by omega))
  exact Loop.item_kept (h.loaded.2.2.2 y (List.mem_append_right _ mem)) fun z own =>
    ⟨own, f.same z (h.wide z own)⟩

end Multisig

end BtcLean.Impl.ISA
