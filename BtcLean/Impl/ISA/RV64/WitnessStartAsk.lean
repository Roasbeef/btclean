import BtcLean.Impl.ISA.RV64.WitnessStartSite

/-!
  # A call of verifyWitnessProgram on RV64

  The engine calls the function with its witness program and with the witness of
  the input. This module names the places of such a call and the ranges that the
  function may change.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (State Word)
open BtcLean.Impl.ISA.Handler (Ground home)
open BtcLean.Impl.ISA.Multisig (Item)

/-- The places and the values of a call. -/
structure Ask where
  /-- The engine, the inputs and the memory at the entry. -/
  G : Ground
  /-- The base of the frame. -/
  f : Word
  /-- The stack below the frame. -/
  d : Nat
  /-- The return address. -/
  link : Word
  /-- The bytes of the program. -/
  prog : Word
  /-- The program. -/
  program : List UInt8
  /-- The rows of the witness. -/
  wit : Word
  /-- The items of the witness. The last one comes first. -/
  items : List Item
  /-- The number of items as the caller gives it. -/
  total : Nat
  /-- The capacity of the witness slice. -/
  room : Nat
  /-- The list of scripts. -/
  table : Word
  /-- The number of scripts in it. -/
  count : Nat
  /-- Its capacity. -/
  capacity : Nat

namespace Ask

/-- The row after the last script, if the list has room for it. -/
def spare (A : Ask) : List (Word × Nat) :=
  if A.count < A.capacity then [(StackPush.slot A.table A.count, 24)] else []

/-- The ranges that the function writes itself: the free row and the header of the
list. -/
def own (A : Ask) : List (Word × Nat) := A.spare ++ [(A.G.vm + 128, 24)]

/-- The ranges that change. The callee setStack writes the main stack. -/
def rs (A : Ask) : List (Word × Nat) := A.own ++ home A.G

/-- The witness as the Script rule sees it. -/
def witness (A : Ask) : List (List UInt8) := (A.items.map Item.bytes).reverse

/-- The words that the frame holds from the start on. -/
def words (A : Ask) : List (Nat × Word) := kept A.link A.G.vm A.wit A.total A.room

/-- Execution is at an offset of the function, before the call of setStack. -/
abbrev At (A : Ask) (J : Word → Prop) (own : List (Word × Nat)) (cost : Nat)
    (l : List (Nat × Word)) (off : Nat) (t : State) : Prop :=
  Site A.G J A.f A.d A.own own cost l off t

end Ask

end BtcLean.Impl.ISA.RV64.WitnessStart
