import BtcLean.Impl.ISA.RV64.CoreTapscriptLoop
import BtcLean.Impl.ISA.Spend.LongestLeaf
import BtcLean.Impl.ISA.Spend.TapNumbers

/-!
  # VerifyWitnessProgram for every Taproot spend on RV64

  The number of witness items besides the annex selects the key path or the
  script path. Without the TAPROOT flag every witness is valid.

  Checked claims:
  * `runs_taproot`: for a version 1 program of 32 bytes the verdict is the one
    of the reference rule, for every witness and every set of flags. The runs
    of the tapscripts in EvalScript are a premise.
  * `leafRuns_every`: the general script loop gives these runs. A tapscript
    that makes a number too long needs the C++ exception runtime.
  * `leafRuns_loop`: the same without this assumption for tapscripts that make
    no number too long.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (TapNumbers Tapscript leaf_longest tapEval)
open BtcLean.Impl.ISA.X86.Eval.Consensus (argument)
open BtcLean.Script (CheckContext SpendError verifyWitnessProgramBy witnessSerializedSize)
open BtcLean.Script.Taproot (annex? stripAnnex)
open BtcLean.Secp256k1 (Point)
open Core.SecpParse (Faithful)
open CoreEval hiding Linked
open CoreSpend hiding Linked
open CoreTapscript (EvalFrom TapLinked)
open CoreWitness

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {cell vec src checker word table tx : Word} {P : SchnorrPlaces}
  {need least cost : Nat} {rows : List StackRow} {ctx : CheckContext} {input : TxIn}
  {out : TxOut} {flags : Script.Flags} {program : List UInt8} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {verdict : Except SpendError Unit}

/-- Each tapscript that the witness reveals has its run from the call of
EvalScript, with at most `cost` requests. -/
def LeafRuns (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (cell checker : Word) (flags : Script.Flags) (ctx : CheckContext)
    (rows : List StackRow) (program : List UInt8) (cost : Nat) : Prop :=
  ∀ (n : Nat) (row last : StackRow), stripAnnex (rows.map StackRow.bytes) =
      (rows.take n).map StackRow.bytes ++ [row.bytes, last.bytes] →
    Tapscript program last.bytes row.bytes →
    ∀ (C : ProgramCall) (start : Memory) (v : State) (data : Word),
      ProgramSetting p H lib S base start C → C.cell = cell → C.hash = program →
      C.flags = argument flags → C.checker = checker →
      TapReady v.mem C.sp (annex? (rows.map StackRow.bytes)) row.bytes
        (witnessSerializedSize (rows.map StackRow.bytes)) →
      EvalFrom p H lib S base v.mem (C.execute v.regs (programEntry + 1812) data row.bytes 3)
        (stackItems (rows.take n)) cost
        (tapEval flags ctx (rows.map StackRow.bytes) row.bytes (stackItems (rows.take n)))

/-- The general script loop runs every tapscript that the witness reveals. If
the reference run of one of them stops at a number that is too long, the
library needs the C++ exception runtime. -/
theorem leafRuns_every (services : Services p H lib S base encode pair)
    (cover : lib.Covers (XOnly.library p encode)) (spend : Spending p H lib S base P ctx input out)
    (timelock : TimelockArgs p H S base P.this table tx ctx)
    (throws : ¬TapNumbers flags ctx (rows.map StackRow.bytes) program → Throws p H lib S base) :
    LeafRuns p H lib S base cell P.this flags ctx rows program
      (tapscriptNeed 402 (longest (rows.map StackRow.bytes))) :=
  fun _ _ _ shape holds _ _ _ _ setting _ _ flags' checker ready =>
    EvalFrom.raise (tapscriptFrom services cover spend timelock setting flags' checker ready
      fun bad => throws fun numbers => numbers _ _ _ shape holds bad)
        (tapscriptNeed_mono (leaf_longest shape))

/-- The general script loop runs every tapscript that the witness reveals, if
the reference run of none of them stops at a number that is too long. -/
theorem leafRuns_loop (services : Services p H lib S base encode pair)
    (cover : lib.Covers (XOnly.library p encode)) (spend : Spending p H lib S base P ctx input out)
    (timelock : TimelockArgs p H S base P.this table tx ctx)
    (numbers : TapNumbers flags ctx (rows.map StackRow.bytes) program) :
    LeafRuns p H lib S base cell P.this flags ctx rows program
      (tapscriptNeed 402 (longest (rows.map StackRow.bytes))) :=
  leafRuns_every services cover spend timelock fun bad => absurd numbers bad

/-- A result with fewer requests is one with more. -/
theorem Runs.more (h : Runs p H lib S base cell program word checker vec least verdict)
    (le : least ≤ need) : Runs p H lib S base cell program word checker vec need verdict := by
  intro C mine k u post cell' hash flags' checker' setting entry next
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm least, ← Nat.add_assoc] at entry
  exact h cell' hash flags' checker' setting entry fun v done =>
    next v { done with work := done.work.fewer }

/-- P2TR. VerifyWitnessProgram has the verdict of the reference rule for every
witness and every set of flags, given that each tapscript that the witness
reveals has its run from the call of EvalScript. -/
theorem runs_taproot (sha : lib.Covers (CoreSha.library p))
    (order : lib.Covers (Compare.library p)) (cover : lib.Covers (XOnly.library p encode))
    (rep : Faithful encode pair) (spend : Spending p H lib S base P ctx input out)
    (tools : Committing p H S base) (tap : TapLinked p H S base)
    (items : WitnessInput p H S base vec src rows) (size : program.length = 32)
    (leaf : LeafRuns p H lib S base cell P.this flags ctx rows program cost) :
    Runs p H lib S base cell program (argument flags) P.this vec (cost + stackUnits rows)
      (verifyWitnessProgramBy flags ctx (rows.map StackRow.bytes) 1 program false) := by
  cases on : flags.taproot with
  | false => exact Runs.more (runs_withoutFlag sha items size on) (Nat.zero_le _)
  | true =>
    by_cases key : (stripAnnex (rows.map StackRow.bytes)).length ≤ 1
    · exact Runs.more (runs_keySpend sha cover rep spend items size on key) (Nat.zero_le _)
    · exact runs_tapscript sha order cover rep spend tools tap items size on (by omega) leaf

end BtcLean.Impl.ISA.RV64.CoreTaproot
