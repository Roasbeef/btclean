import BtcLean.Impl.ISA.LoopJob
import BtcLean.Impl.ISA.LoopTurn
import BtcLean.Impl.ISA.X86.TapStartRun

/-!
  # The new objects of a tapscript in btcd's loop on x86-64

  verifyWitnessProgram makes a longer list of scripts and the Taproot data. The opcodes of
  the tapscript change two fields of the data: the position of the last OP_CODESEPARATOR and
  the budget for signatures. The list and the other fields are inputs of the run.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (DisjointRead Memory Word)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Taproot (TapReady)
open BtcLean.Impl.ISA.X86.WitnessTree (tapBudget)
open BtcLean.Script.Taproot (tapLeafHash)

/-- The new inputs: the list of scripts at `new`, and the fields of the Taproot data at `obj`
that no opcode changes. -/
def leafInputs (new obj x : Word) : Prop :=
  Hits (new, 96) x ∨ Hits (obj, 24) x ∨ Hits (obj + 28, 32) x ∨ Hits (obj + 64, 1) x

/-- They lie in the two objects. -/
theorem leafInputs_part {new obj x : Word} (h : leafInputs new obj x) :
    Hits (new, 96) x ∨ Hits (obj, 72) x := by
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (Part.head (by decide) x h)
  · exact .inr (Part.at_ (s := (obj, 72)) 28 32 (show 28 + 32 ≤ 72 by decide) x h)
  · exact .inr (Part.at_ (s := (obj, 72)) 64 1 (show 64 + 1 ≤ 72 by decide) x h)

/-- The list of scripts at `new` and the Taproot data at `obj` for the script and the items of
the witness. The memory was `m` at the end of the output script, and `heap` is the present
one. -/
structure LeafReady (j : Job) (w : Turn) (new obj : Word) (items : List Item)
    (script : List UInt8) (m heap : Memory) : Prop where
  /-- The Taproot data is a new object. -/
  object : New j.p j.H obj 72 m heap
  /-- It is aligned, and it is not at address zero. -/
  place : obj.toNat % 8 = 0 ∧ obj ≠ 0
  /-- The list is another object. -/
  apart : DisjointRead new 96 obj 72
  /-- Its contents. -/
  ready : TapReady j.p w.I heap obj (tapBudget items) (items.map Item.bytes).reverse
    (tapLeafHash 0xc0 script)

end BtcLean.Impl.ISA.X86.Loop
