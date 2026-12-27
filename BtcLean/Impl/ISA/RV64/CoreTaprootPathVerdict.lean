import BtcLean.Impl.ISA.RV64.CoreTaprootScriptPath
import BtcLean.Impl.ISA.RV64.CoreTaprootVerdict
import BtcLean.Impl.ISA.Spend.ScriptPathRows

/-!
  # The verdict of RV64 VerifyWitnessProgram for Taproot script paths

  Checked claims:
  * With at least two items besides the annex, the function has the verdict of
    the reference or arrives at the run of a tapscript.
  * A leaf that is not a tapscript gives the verdict of the reference without
    a premise on a run.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (Tapscript annexRows lastTwo path_eq taproot_eq taprootBit versionsBit)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (CheckContext verifyTaprootBy verifyWitnessProgramBy)
open BtcLean.Script.Taproot (annex? stripAnnex)
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize
open Core.SecpParse (Faithful)
open CoreScriptHash (VerifySite)
open CoreSpend hiding Linked
open CoreWitness

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell vec src : Word} {C : ProgramCall} {P : SchnorrPlaces}
  {mine : List (Word × Nat)} {k : Nat} {rows : List StackRow} {u : State} {post : State → Prop}
  {ctx : CheckContext} {input : TxIn} {out : TxOut} {flags : Script.Flags} {program : List UInt8}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- With at least two items besides the annex the function has the verdict of
the reference or arrives at the run of the tapscript. -/
theorem scriptSpend (sha : lib.Covers (CoreSha.library p))
    (order : lib.Covers (Compare.library p)) (cover : lib.Covers (XOnly.library p encode))
    (rep : Faithful encode pair) (world : ProgramSetting p H lib S base start C)
    (spend : Spending p H lib S base P ctx input out) (tools : Committing p H S base)
    (size : C.hash.length = 32) (input' : RowsInput H p.readable S base src rows)
    (flags' : C.flags = X86.Eval.Consensus.argument flags)
    (two : 2 ≤ (stripAnnex (rows.map StackRow.bytes)).length)
    (site : VerifySite (C.tap vec src rows.length) (programEntry + 870) u)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem (startCells C) [])
    (next : ∀ v, ProgramDone p H S base start C mine k
      (spendValue (verifyTaprootBy flags ctx (rows.map StackRow.bytes) C.hash))
      (spendStatus (verifyTaprootBy flags ctx (rows.map StackRow.bytes) C.hash)) v →
      Served p lib post v)
    (exec : ∀ n row last, stripAnnex (rows.map StackRow.bytes) =
        (rows.take n).map StackRow.bytes ++ [row.bytes, last.bytes] →
      rows[n]? = some row → rows[n + 1]? = some last → Tapscript C.hash last.bytes row.bytes →
      ∀ v, Leaf p H S base start vec src C mine k n (annex? (rows.map StackRow.bytes))
        row.bytes v → Served p lib post v) :
    Served p lib post u := by
  have many : 2 ≤ rows.length := by
    refine le_trans two ?_
    unfold stripAnnex
    split <;> simp
  obtain ⟨j, count⟩ := Nat.exists_eq_add_of_le' many
  rw [count] at site
  refine splitAnnex (n := j) world sha input' count site h fun v other at_ marked => ?_
  obtain ⟨n, number, strip, annexIs⟩ := annexRows two count at_
  have fit : n + 2 ≤ rows.length := by
    rw [count, ← number]
    split <;> omega
  obtain ⟨row, scriptAt⟩ : ∃ r, rows[n]? = some r := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨last, controlAt⟩ : ∃ r, rows[n + 1]? = some r := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [lastTwo scriptAt controlAt] at strip
  rw [number, ← annexIs] at marked
  rw [path_eq strip] at next
  exact scriptPath sha order cover rep world spend tools size input' scriptAt controlAt
    (by rw [flags', versionsBit]) marked next (exec n row last strip scriptAt controlAt)

/-- P2TR, script path without a run. With the TAPROOT flag
VerifyWitnessProgram has the verdict of the reference rule for every witness
with at least two items besides the annex, unless the last two are a
tapscript and its control block for the output key. -/
theorem runs_otherLeaf (sha : lib.Covers (CoreSha.library p))
    (order : lib.Covers (Compare.library p)) (cover : lib.Covers (XOnly.library p encode))
    (rep : Faithful encode pair) (spend : Spending p H lib S base P ctx input out)
    (tools : Committing p H S base) (input' : WitnessInput p H S base vec src rows)
    (size : program.length = 32) (on : flags.taproot = true)
    (two : 2 ≤ (stripAnnex (rows.map StackRow.bytes)).length)
    (other : ∀ items script control, stripAnnex (rows.map StackRow.bytes) =
      items ++ [script, control] → ¬Tapscript program control script) :
    Runs p H lib S base cell program (X86.Eval.Consensus.argument flags) P.this vec 0
      (verifyWitnessProgramBy flags ctx (rows.map StackRow.bytes) 1 program false) := by
  intro C mine k u post _ hash flags' checker setting entry next
  subst hash
  rw [taproot_eq size, on] at next
  refine begin setting sha input' entry size fun v site h => ?_
  rw [ite_eq_right (by rw [flags', taprootBit, on]; decide)] at site
  exact scriptSpend sha order cover rep setting spend tools size input'.items flags' two site h
    next fun n row last shape _ _ holds => absurd holds (other _ _ _ shape)

end BtcLean.Impl.ISA.RV64.CoreTaproot
