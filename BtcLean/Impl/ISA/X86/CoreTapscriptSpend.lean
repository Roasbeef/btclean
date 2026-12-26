import BtcLean.Impl.ISA.X86.CoreTaprootPathVerdict
import BtcLean.Impl.ISA.X86.CoreTapscriptPath

/-!
  # Taproot script-path spends with a tapscript in x86-64 VerifyWitnessProgram

  Checked claims:
  * When the last two items besides the annex are a tapscript and its control
    block for the output key, the function has the verdict of the reference
    rule, given the run of the tapscript from the call of EvalScript.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked Spending
open BtcLean.Impl.ISA.X86.CoreTapscript (EvalFrom TapLinked tapRule tapRule_eq)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (SpendContext verifyTaproot verifyWitnessProgram tapleafHash
  tapscriptLeafVersion witnessSerializedSize)
open BtcLean.Script.Taproot (annex? stripAnnex)
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize
open Core.SecpParse (Faithful)
open Witness
open Spend (taproot_eq taprootBit)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {fs vec src : Word} {P : SchnorrPlaces} {cost : Nat} {rows : List StackRow}
  {ctx : SpendContext} {input : TxIn} {out : TxOut} {flags : Script.Flags}
  {program : List UInt8} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The flag that discourages OP_SUCCESS is a policy flag. -/
theorem successBit : Eval.Consensus.argument flags &&& 524288#64 = 0 := by
  have mask := (Spend.coreFlagWord_masks flags).2.2.2.2.2.2.2
  rw [Eval.Consensus.argument]
  generalize Spend.coreFlagWord flags = w at *
  bv_decide

/-- The tapscript `script` run on the stack `items` in the reference. -/
def tapEval (flags : Script.Flags) (ctx : SpendContext) (witness : List (List UInt8))
    (script : List UInt8) (items : List (List UInt8)) :=
  Script.eval flags .tapscript (ctx.signatureChecker (annex? witness)
    (some (tapleafHash tapscriptLeafVersion script))) (witnessSerializedSize witness + 50) script
    items

/-- The reference rule when the commitment holds for a tapscript. -/
theorem tapscript_eq {items : List (List UInt8)} {script control : List UInt8}
    {witness : List (List UInt8)} (shape : stripAnnex witness = items ++ [script, control])
    (holds : Tapscript program control script) :
    verifyTaproot flags ctx witness program =
      tapRule script items.reverse (tapEval flags ctx witness script items.reverse) := by
  rw [path_eq shape, tapRule_eq]
  obtain ⟨⟨cb, parsed, version⟩, valid⟩ := holds
  simp only [pathRule, parsed, valid, version, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- P2TR, script path with a tapscript. With the TAPROOT flag
VerifyWitnessProgram has the verdict of the reference rule for every witness
with at least two items besides the annex, given that each tapscript it may
run has its run from the call of EvalScript at the cost `cost`. -/
theorem runs_tapscript (sha : lib.Covers (CoreSha.library p))
    (order : lib.Covers (compareLibrary p)) (cover : lib.Covers (XOnly.library p encode))
    (rep : Faithful encode pair) (spend : Spending p H S base P ctx input out)
    (tools : Committing p H S base) (tap : TapLinked p base)
    (input' : WitnessInput p H S base vec src rows)
    (size : program.length = 32) (on : flags.taproot = true)
    (two : 2 ≤ (stripAnnex (rows.map StackRow.bytes)).length)
    (leaf : ∀ (n : Nat) (row last : StackRow), stripAnnex (rows.map StackRow.bytes) =
        (rows.take n).map StackRow.bytes ++ [row.bytes, last.bytes] →
      Tapscript program last.bytes row.bytes →
      ∀ (C : ProgramCall) (start : Memory) (v : State) (data : Word),
        ProgramSetting p H lib S base start fs C → C.hash = program →
        C.flags = Eval.Consensus.argument flags → C.checker = P.this →
        TapReady v.mem C.sp (annex? (rows.map StackRow.bytes)) row.bytes
          (witnessSerializedSize (rows.map StackRow.bytes)) →
        EvalFrom p H lib S base v.mem fs
          (C.execute v.regs (programEntry + 2718) data row.bytes 3) (stackItems (rows.take n))
          cost (tapEval flags ctx (rows.map StackRow.bytes) row.bytes (stackItems (rows.take n)))) :
    Runs p H lib S base fs program (Eval.Consensus.argument flags) P.this vec
      (cost + rows.length)
      (verifyWitnessProgram flags ctx (rows.map StackRow.bytes) 1 program false) := by
  intro C mine k u post hash flags' checker setting entry next
  subst hash
  rw [taproot_eq size, on] at next
  refine begin setting input' entry size fun v site kind h => ?_
  rw [ite_eq_right (by rw [flags', taprootBit, on]; decide)] at site
  refine scriptSpend sha order cover rep setting spend tools size input'.items flags' two site kind
    h (fun v done => next v { done with work := done.work.fewer })
    fun n row last shape scriptAt controlAt holds v leafAt => ?_
  obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.mp controlAt
  rw [show k + (cost + rows.length) = k + (rows.length - (n + 2)) + cost + n + 1 + 1 by omega]
    at leafAt
  refine tapscriptRun setting tap (by rw [flags']; exact successBit) input' scriptAt leafAt
    (fun v data ready => leaf n row last shape holds C _ v data setting rfl flags' checker ready)
    fun w done => next w ?_
  rw [tapscript_eq shape holds]
  exact { done with work := done.work.fewer }

end BtcLean.Impl.ISA.X86.CoreTaproot
