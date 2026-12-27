import BtcLean.Impl.ISA.RV64.Chain.WitnessProgram.Copy

/-!
# Core's witness program test on RV64

`CScript::IsWitnessProgram` recognizes the outputs of segregated witness. Core
calls it for the script of the spent output and for the redeem script.

Checked claims:

* `leads_isWitnessProgram`: the machine code returns the version and the
  program of the Lean rule `witnessProgram?`, or false.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {cell s : Word} {bytes program : List UInt8} {v : Nat} {m mid heap : Memory}

/-- `CScript::IsWitnessProgram` recognizes the witness programs and returns
their version and their bytes. -/
theorem leads_isWitnessProgram (host : Host p lib cell m)
    (code : Linked p CoreConnectRV64.image m) (cover : lib.Covers (heapLibrary H))
    (site : ProgramSite p H r bytes s m) :
    Leads p lib ⟨coreRV64IsWitnessProgramBase, r, m⟩ (ProgramBack p H r bytes m) := by
  refine (programTest host code site).bind ?_
  rintro t (done | ⟨v, program, found, now⟩)
  · exact .done done
  obtain ⟨low, high, small, _⟩ := program_rest found
  refine (programRange site small ⟨low, high⟩ now).bind ?_
  rintro ⟨pc, u, heap⟩ ⟨at_, u2, u8, u9, u18, u21, kept, saved, old, script, value⟩
  dsimp only at at_ u2 u8 u9 u18 u21 kept saved old script value
  subst at_
  exact programCopy cover site found u2 u8 u9 u18 u21 kept saved old script value

end BtcLean.Impl.ISA.RV64.Chain
