import BtcLean.Impl.ISA.X86.PayToHashSetLongRun
import BtcLean.Impl.ISA.X86.WitnessStartOutcome

/-!
  # verifyWitnessProgram has put many items on the main stack on x86-64

  This module contains only definitions.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (DisjointRead Memory Word)
open BtcLean.Impl.ISA.Loop (Rows ScriptAt Starts sent)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Holds)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The function returned nil, and the script has a stack of any size. The list of scripts at `new`
has room for `limit` scripts, and the script is its last entry. The main stack holds the items
`rest` in the table at `table`, which has `cap` rows. It is the old table at `main`, or it was free
in the memory `first`. -/
structure Stowed (p : Permissions) (H : GoHeap) (I : Word → Prop) (vm main : Word) (v : Setup)
    (new : Word) (limit : Nat) (text : Word) (room : Nat) (script : List UInt8) (rest : List Item)
    (table : Word) (cap : Nat) (first m : Memory) : Prop where
  /-- The words of the engine outside the header of the main stack. -/
  fields : Holds m vm (({ v with
    list := new, count := v.count + 1, limit := limit } : Setup).others)
  /-- The header of the main stack. -/
  header : SliceAt m (vm + 288) table (word rest.length) (word cap)
  /-- The entry of the script was free, or it is the free row of the old list. -/
  fresh : ∀ x, Hits (new + word (24 * v.count), 24) x →
    H.live m x ∧ (¬H.live first x ∨ ∃ r ∈ v.rows, Hits r x)
  /-- The script. -/
  entry : ScriptAt p (fun x => I x ∨ Hits (new + word (24 * v.count), 24) x) m new v.count text room
    script
  /-- The rows of the main stack. -/
  rows : Rows m table rest
  /-- Its items. -/
  items : ∀ x ∈ rest, x.At p I m
  /-- The table. A new one is aligned. -/
  place : table = main ∧ cap = 1003 ∨ New p H table (24 * cap) first m ∧ table.toNat % 8 = 0
  /-- The entry of the script is no part of it. -/
  apart : DisjointRead (new + word (24 * v.count)) 24 table (24 * cap)
  /-- It has room for the items, but not much more. -/
  size : rest.length ≤ cap ∧ 1003 ≤ cap ∧ (cap = 1003 ∨ cap ≤ 2 * rest.length)

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {vm main new text table : Word}
  {v : Setup} {limit room cap cost : Nat} {script : List UInt8} {rest : List Item}
  {first old m : Memory}

/-- What was free later was also free before. -/
theorem Stowed.before (h : Stowed p H I vm main v new limit text room script rest table cap first m)
    (grown : H.Grown cost old first) :
    Stowed p H I vm main v new limit text room script rest table cap old m :=
  { h with
    fresh := fun x hit => ⟨(h.fresh x hit).1, (h.fresh x hit).2.imp_left fun free was =>
      free (grown.live _ was)⟩
    place := h.place.imp_right fun new => ⟨new.1.before grown, new.2⟩ }

/-- The function returned an error, and the program starts no script. Or it returned nil, and the
script and its stack are in place, maybe in a new table. -/
def Deepened (p : Permissions) (H : GoHeap) (I : Word → Prop) (vm main : Word) (v : Setup)
    (program : List UInt8) (items : List Item) (first : Memory) (t : State) : Prop :=
  (t.regs 0 ≠ 0 ∧ ∀ script stack, ¬Starts program (sent items) script stack) ∨
    (t.regs 0 = 0 ∧ ∃ new limit text room script rest table cap,
      Starts program (sent items) script (rest.map Item.bytes) ∧ items.length = rest.length + 1 ∧
      Stowed p H I vm main v new limit text room script rest table cap first t.mem)

end BtcLean.Impl.ISA.X86.WitnessStart
