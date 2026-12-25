import BtcLean.Impl.ISA.LoopScript
import BtcLean.Impl.ISA.LoopWitnessItems
import BtcLean.Impl.ISA.TapReady
import BtcLean.Impl.ISA.X86.GoNew
import BtcLean.Impl.ISA.X86.TapStartHanded

/-!
  # A tapscript is ready to run on x86-64
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.Loop (Rows ScriptAt)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Holds)
open BtcLean.Impl.ISA.Taproot (TapReady)

/-- verifyWitnessProgram returned nil for a tapscript. The list of scripts at `new` has the
script as its last entry, and the main stack holds the items `rest`. The Taproot data at `o`
is ready for the script. The memory was `first` at the entry. -/
structure TapStarted (p : Permissions) (H : GoHeap) (I : Word → Prop) (vm main : Word)
    (v : Setup) (new text : Word) (room : Nat) (script : List UInt8) (rest : List Item)
    (o budget : Word) (witness : List (List UInt8)) (leaf : List UInt8) (first m : Memory) :
    Prop where
  /-- The words of the engine. -/
  fields : Holds m vm
    (({ v with list := new, count := 3, limit := 4, items := rest.length } : Setup).tapFields
      main o)
  /-- The new list. -/
  list : New p H new 96 first m
  /-- The script. -/
  entry : ScriptAt p (fun x => I x ∨ Hits (new, 96) x) m new 2 text room script
  /-- The rows of the main stack. -/
  rows : Rows m main rest
  /-- Its items. -/
  items : ∀ x ∈ rest, x.At p I m
  /-- The Taproot data. -/
  object : New p H o 72 first m
  /-- It is aligned, is not at address zero, and lies apart from the engine and the list. -/
  place : o.toNat % 8 = 0 ∧ o ≠ 0 ∧ DisjointRead o 72 vm 440 ∧ DisjointRead new 96 o 72
  /-- Its contents. -/
  ready : TapReady p I m o budget witness leaf

end BtcLean.Impl.ISA.X86.WitnessStart
