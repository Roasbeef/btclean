import BtcLean.Impl.ISA.LoopSpare
import BtcLean.Impl.ISA.RV64.LoopPassing

/-!
  # Step after a successful call of verifyWitnessProgram on RV64

  The list of scripts has the witness script at its end, and the main stack holds the
  other items of the witness. This module only has the statement.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The engine is ready for the witness script. The set `J` has the new inputs: the rows
of the new list and the bytes of the script. The words of the engine are not among
them. -/
structure Verified (j : Job) (w : Turn) (back link : Word) (n capacity cost : Nat)
    (J : Word → Prop) (arr text : Word) (cap : Nat) (script : List UInt8) (rest : List Item)
    (m heap : Memory) : Prop where
  /-- What Step needs later. -/
  passing : Passing j w back link n (spareRows j.pl capacity ++ turnWords j.pl) cost m heap
  /-- The new list. -/
  list : readLE heap (j.pl.vm + 128) 8 = arr ∧
    readLE heap (j.pl.vm + 136) 8 = word (j.pl.count + 1)
  /-- Its last entry. -/
  entry : ScriptAt j.p (fun x => w.I x ∨ J x) heap arr j.pl.count text cap script
  /-- The main stack. -/
  stack : Stacked j.p w.I heap (j.pl.vm + 296) j.pl.main j.pl.rows rest
  /-- It is within the limit. -/
  few : rest.length ≤ 1000
  /-- The new inputs lie outside of the stack of the loop. -/
  off : ∀ x, J x → w.a.Off x ∧ j.H.Safe w.a.sp heap x
  /-- They are in no word that the loop owns. -/
  clear : ∀ x, J x → ∀ r, r ∈ stillWords j.pl.vm ∨
    r ∈ cells j.pl w.conds w.room j.ctx.sigVersion → ¬Hits r x

end BtcLean.Impl.ISA.RV64.Loop
