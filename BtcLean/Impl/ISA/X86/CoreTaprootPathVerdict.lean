import BtcLean.Impl.ISA.X86.CoreTaprootScriptPath
import BtcLean.Impl.ISA.X86.CoreTaprootVerdict

/-!
  # Taproot script-path spends in x86-64 VerifyWitnessProgram

  Checked claims:
  * For a witness with at least two items besides the annex, the function has
    the verdict of the reference rule or arrives at the run of the tapscript.
  * It arrives there only if the commitment holds and the leaf has the
    tapscript version. For every other such witness it returns the verdict.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked Spending
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (CheckContext verifyTaprootBy verifyWitnessProgramBy executeWitnessScript
  tapleafHash tapscriptLeafVersion witnessSerializedSize)
open BtcLean.Script.Taproot (annex? annex?_eq_some_iff stripAnnex)
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize
open Core.SecpParse (Faithful)
open Witness
open Spend (taproot_eq taprootBit)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs checker vec src : Word} {C : ProgramCall} {P : SchnorrPlaces}
  {mine : List (Word × Nat)} {k n : Nat} {rows : List StackRow} {u : State} {post : State → Prop}
  {ctx : CheckContext} {input : TxIn} {out : TxOut} {flags : Script.Flags}
  {witness items : List (List UInt8)} {program script control : List UInt8}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The reference rule for a script path. -/
theorem path_eq (shape : stripAnnex witness = items ++ [script, control]) :
    verifyTaprootBy flags ctx witness program = pathRule program control script
      (executeWitnessScript flags .tapscript (ctx.spendChecker.signatureChecker (annex? witness)
        (some (tapleafHash tapscriptLeafVersion script))) (witnessSerializedSize witness + 50)
        script items.reverse) := by
  unfold verifyTaprootBy pathRule
  rw [shape]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  cases Script.Taproot.ControlBlock.parse control with
  | none => rfl
  | some cb =>
    dsimp only
    split_ifs with _ version
    · rfl
    · rw [version]
    · rfl

/-- The flag for unknown leaf versions is a policy flag. -/
theorem versionsBit : Eval.Consensus.argument flags &&& 262144#64 = 0 := by
  have mask := (Spend.coreFlagWord_masks flags).2.2.2.2.2.2.2
  rw [Eval.Consensus.argument]
  generalize Spend.coreFlagWord flags = w at *
  bv_decide

/-- The items besides the annex and the last two of them. -/
private theorem lastTwo {row last : StackRow} (scriptAt : rows[n]? = some row)
    (controlAt : rows[n + 1]? = some last) :
    (rows.take (n + 2)).map StackRow.bytes =
      (rows.take n).map StackRow.bytes ++ [row.bytes, last.bytes] := by
  rw [List.take_add_one, List.take_add_one, scriptAt, controlAt]
  simp

/-- With at least two items besides the annex the function has the verdict of
the reference or arrives at the run of the tapscript. -/
theorem scriptSpend (sha : lib.Covers (CoreSha.library p))
    (order : lib.Covers (compareLibrary p)) (cover : lib.Covers (XOnly.library p encode))
    (rep : Faithful encode pair) (world : ProgramSetting p H lib S base start fs C)
    (spend : Spending p H lib S base P ctx input out) (tools : Committing p H S base)
    (size : C.hash.length = 32) (input' : RowsInput H p.readable S base src rows)
    (flags' : C.flags = Eval.Consensus.argument flags)
    (two : 2 ≤ (stripAnnex (rows.map StackRow.bytes)).length)
    (site : ProgramSite C fs (programEntry + 1328) u) (kind : Kind C vec src rows.length u)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem
      (startCells C rows.length) [])
    (next : ∀ v, ProgramDone p H S base start fs C mine k
      (spendValue (verifyTaprootBy flags ctx (rows.map StackRow.bytes) C.hash))
      (spendStatus (verifyTaprootBy flags ctx (rows.map StackRow.bytes) C.hash)) v →
      Served p lib post v)
    (exec : ∀ n row last, stripAnnex (rows.map StackRow.bytes) =
        (rows.take n).map StackRow.bytes ++ [row.bytes, last.bytes] →
      rows[n]? = some row → rows[n + 1]? = some last → Tapscript C.hash last.bytes row.bytes →
      ∀ v, Leaf p H S base start fs vec src C mine k (n + 2) (annex? (rows.map StackRow.bytes))
        row.bytes v → Served p lib post v) :
    Served p lib post u := by
  have many : 2 ≤ rows.length := by
    refine le_trans two ?_
    unfold stripAnnex
    split <;> simp
  obtain ⟨j, count⟩ := Nat.exists_eq_add_of_le' many
  refine splitAnnex (n := j) world sha input' count site kind h fun v other at_ marked => ?_
  have final : (rows.map StackRow.bytes).getLast? = some other.bytes := by
    rw [List.getLast?_map, List.getLast?_eq_getElem?, count, show j + 2 - 1 = j + 1 by omega, at_]
    rfl
  have rule : ∃ n, (if other.bytes.head? = some 0x50 then j + 1 else j + 2) = n + 2 ∧
      stripAnnex (rows.map StackRow.bytes) = (rows.take (n + 2)).map StackRow.bytes ∧
      annex? (rows.map StackRow.bytes) =
        (if other.bytes.head? = some 0x50 then some other.bytes else none) := by
    by_cases is : other.bytes.head? = some 0x50
    · have has : annex? (rows.map StackRow.bytes) = some other.bytes :=
        (annex?_eq_some_iff _ _).mpr ⟨by simpa using many, final, is⟩
      have strip := Script.Taproot.stripAnnex_of_annex?_eq_some has
      rw [strip, List.length_dropLast, List.length_map, count] at two
      refine ⟨j - 1, by rw [ite_eq_left is]; omega, ?_, by rw [has, ite_eq_left is]⟩
      rw [strip, List.dropLast_eq_take, List.length_map, count, List.map_take]
      congr 1
      omega
    · have has : annex? (rows.map StackRow.bytes) = none := by
        by_contra some
        obtain ⟨a, eq⟩ := Option.ne_none_iff_exists'.mp some
        obtain ⟨-, same, first⟩ := (annex?_eq_some_iff _ _).mp eq
        rw [final] at same
        exact is (Option.some.inj same ▸ first)
      refine ⟨j, by rw [ite_eq_right is], ?_, by rw [has, ite_eq_right is]⟩
      rw [Script.Taproot.stripAnnex_of_annex?_eq_none has, ← count, List.take_length]
  obtain ⟨n, number, strip, annexIs⟩ := rule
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
    (order : lib.Covers (compareLibrary p)) (cover : lib.Covers (XOnly.library p encode))
    (rep : Faithful encode pair) (spend : Spending p H lib S base P ctx input out)
    (tools : Committing p H S base) (input' : WitnessInput p H S base vec src rows)
    (size : program.length = 32) (on : flags.taproot = true)
    (two : 2 ≤ (stripAnnex (rows.map StackRow.bytes)).length)
    (other : ∀ items script control, stripAnnex (rows.map StackRow.bytes) =
      items ++ [script, control] → ¬Tapscript program control script) :
    Runs p H lib S base fs program (Eval.Consensus.argument flags) P.this vec 0
      (verifyWitnessProgramBy flags ctx (rows.map StackRow.bytes) 1 program false) := by
  intro C mine k u post hash flags' checker setting entry next
  subst hash
  rw [taproot_eq size, on] at next
  refine begin setting input' entry size fun v site kind h => ?_
  rw [ite_eq_right (by rw [flags', taprootBit, on]; decide)] at site
  exact scriptSpend sha order cover rep setting spend tools size input'.items flags' two site kind h
    next fun n row last shape _ _ holds => absurd holds (other _ _ _ shape)

end BtcLean.Impl.ISA.X86.CoreTaproot
