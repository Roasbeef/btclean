import BtcLean.Impl.ISA.RV64.CoreTaprootPathVerdict
import BtcLean.Impl.ISA.RV64.CoreTapscriptPath

/-!
  # The verdict of RV64 VerifyWitnessProgram for tapscripts

  Checked claims:
  * With the TAPROOT flag the function has the verdict of the reference for
    every witness with at least two items besides the annex.
  * If the leaf is a tapscript, its run from the call of EvalScript is a
    premise. The premise gets the execution data with the leaf hash, the
    annex and the budget.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (Tapscript successBit tapEval taproot_eq taprootBit tapscript_eq)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext verifyWitnessProgram witnessSerializedSize)
open BtcLean.Script.Taproot (annex? stripAnnex)
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize
open Core.SecpParse (Faithful)
open CoreSpend hiding Linked
open CoreTapscript (EvalFrom TapLinked)
open CoreWitness

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {cell vec src : Word} {P : SchnorrPlaces} {cost : Nat} {rows : List StackRow}
  {ctx : SpendContext} {input : TxIn} {out : TxOut} {flags : Script.Flags}
  {program : List UInt8} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- P2TR, script path with a tapscript. With the TAPROOT flag
VerifyWitnessProgram has the verdict of the reference rule for every witness
with at least two items besides the annex, given that each tapscript it may
run has its run from the call of EvalScript at the cost `cost`. -/
theorem runs_tapscript (sha : lib.Covers (CoreSha.library p))
    (order : lib.Covers (Compare.library p)) (cover : lib.Covers (XOnly.library p encode))
    (rep : Faithful encode pair) (spend : Spending p H S base P ctx input out)
    (tools : Committing p H S base) (tap : TapLinked p H S base)
    (input' : WitnessInput p H S base vec src rows)
    (size : program.length = 32) (on : flags.taproot = true)
    (two : 2 ≤ (stripAnnex (rows.map StackRow.bytes)).length)
    (leaf : ∀ (n : Nat) (row last : StackRow), stripAnnex (rows.map StackRow.bytes) =
        (rows.take n).map StackRow.bytes ++ [row.bytes, last.bytes] →
      Tapscript program last.bytes row.bytes →
      ∀ (C : ProgramCall) (start : Memory) (v : State) (data : Word),
        ProgramSetting p H lib S base start C → C.cell = cell → C.hash = program →
        C.flags = X86.Eval.Consensus.argument flags → C.checker = P.this →
        TapReady v.mem C.sp (annex? (rows.map StackRow.bytes)) row.bytes
          (witnessSerializedSize (rows.map StackRow.bytes)) →
        EvalFrom p H lib S base v.mem (C.execute v.regs (programEntry + 1812) data row.bytes 3)
          (stackItems (rows.take n)) cost
          (tapEval flags ctx (rows.map StackRow.bytes) row.bytes (stackItems (rows.take n)))) :
    Runs p H lib S base cell program (X86.Eval.Consensus.argument flags) P.this vec
      (cost + rows.length)
      (verifyWitnessProgram flags ctx (rows.map StackRow.bytes) 1 program false) := by
  intro C mine k u post cell' hash flags' checker setting entry next
  subst hash
  rw [taproot_eq size, on] at next
  refine begin setting sha input' entry size fun v site h => ?_
  rw [ite_eq_right (by rw [flags', taprootBit, on]; decide)] at site
  refine scriptSpend sha order cover rep setting spend tools size input'.items flags' two site
    h (fun v done => next v { done with work := done.work.fewer })
    fun n row last shape scriptAt controlAt holds v leafAt => ?_
  obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.mp controlAt
  rw [show k + (cost + rows.length) = k + (rows.length - (n + 2)) + cost + n + 1 + 1 by omega]
    at leafAt
  refine tapscriptRun setting tap (by rw [flags']; exact successBit) input' scriptAt leafAt
    (fun v data ready =>
      leaf n row last shape holds C _ v data setting cell' rfl flags' checker ready)
    fun w done => next w ?_
  rw [tapscript_eq shape holds]
  exact { done with work := done.work.fewer }

end BtcLean.Impl.ISA.RV64.CoreTaproot
