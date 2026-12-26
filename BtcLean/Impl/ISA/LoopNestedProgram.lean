import BtcLean.Impl.ISA.LoopNestedRule
import BtcLean.Impl.ISA.LoopProgram
import BtcLean.Impl.ISA.LoopProgramRule
import BtcLean.Impl.ISA.LoopRedeemBy

/-!
  # A redeem script that leaves a witness program

  For a witness program inside P2SH the engine has the program and the witness from the start.
  They wait there while the input script, the output script and the redeem script run. This
  module does not depend on the architecture.

  Checked claims:
  * These facts need only the inputs and the last fields of the engine.
  * If the redeem script is a program with version zero, then the rule for its run is the
    rule for this program.
  * With the canonical push of the redeem script as the input script, this is the verdict of
    `verifyScript`.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context Flags SpendContext isPayToScriptHash pushEncoding verifyScript
  witnessProgram?)
open BtcLean.Script.Interpreter (run)

/-- The engine holds a version-zero program and the witness of the input `i`. -/
def Asks (j : Job) (i : Nat) (prog : Word) (program : List UInt8) (wit : Word)
    (items : List Item) (room : Nat) (I : Word → Prop) (m : Memory) : Prop :=
  WitnessInput j.p j.pl.vm i prog program wit items room I m ∧
    Programs j.pl.vm prog program.length m

/-- The rule for a redeem script that leaves the program. -/
def RunsProgram (ctx : Context) (program : List UInt8) (witness : List (List UInt8))
    (redeem : List UInt8) (rest : List (List UInt8)) : Prop :=
  ProgramLeft ctx program witness
    ((run { ctx with script := redeem } redeem (.initial rest 0)).map (·.stack))

variable {j : Job} {m heap : Memory} {prog wit : Word} {program redeem : List UInt8}
  {items : List Item} {i room : Nat} {ctx : Context} {witness rest : List (List UInt8)}

/-- The words of the engine for the program are among its last fields. -/
theorem Programs.kept {vm : Word} {size : Nat} (h : Programs vm prog size m)
    (fits : vm.toNat + 440 ≤ 2 ^ 64) (last : ∀ x, Hits (vm + 384, 48) x → heap x = m x) :
    Programs vm prog size heap := by
  have base : (vm + 384).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (384 : Word).toNat = 384 by decide]
    omega
  have at_ (off : Nat) (inner : off + 8 ≤ 48) :
      readLE heap (vm + (384 + word off)) 8 = readLE m (vm + (384 + word off)) 8 := by
    rw [← BitVec.add_assoc]
    exact read_part last base inner
  exact ⟨(at_ 8 (by decide)).trans h.1, (at_ 16 (by decide)).trans h.2.1,
    (at_ 0 (by decide)).trans h.2.2⟩

/-- These facts need only the inputs and the last fields of the engine. -/
theorem Asks.steady {I J : Word → Prop} (h : Asks j i prog program wit items room I m)
    (fits : j.pl.vm.toNat + 440 ≤ 2 ^ 64) (same : ∀ x, I x → J x ∧ heap x = m x)
    (last : ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x) :
    Asks j i prog program wit items room J heap :=
  ⟨h.1.steady same, h.2.kept fits last⟩

/-- A redeem script that meets the rule parses. -/
theorem runsProgram_parses (h : RunsProgram ctx program witness redeem rest) :
    Spend.Parses redeem := by
  unfold RunsProgram at h
  cases result : run { ctx with script := redeem } redeem (.initial rest 0) with
  | error e =>
    rw [result] at h
    exact h.elim
  | ok st => exact Spend.parses_of_run result

/-- The rule for the redeem script and the witness, as a rule for the program. -/
theorem runsProgram_iff (found : witnessProgram? redeem = some (0, program)) :
    RunsProgram ctx program witness redeem [] ↔ ProgramRule ctx program witness [program, []] := by
  have left := evalList_program (ctx := ctx) (stack := []) found (by decide)
  rw [evalList] at left
  unfold RunsProgram
  cases result : run { ctx with script := redeem } redeem (.initial [] 0) with
  | error e => rw [result] at left; cases left
  | ok st =>
    rw [result] at left
    have eq : st.stack = [program, []] := Except.ok.inj left
    change ProgramRule _ program _ st.stack ↔ _
    rw [eq]

/-- The rule for all scripts of a version-zero program inside P2SH. -/
theorem nested_iff {flags : Flags} {spend : SpendContext} {pk : List UInt8}
    (found : witnessProgram? redeem = some (0, program)) (lock : isPayToScriptHash pk = true)
    (p2sh : flags.p2sh = true) (active : flags.witness = true) (some : List UInt8) :
    RedeemedBy (RunsProgram ⟨flags, .base, spend.signatureChecker none none, some⟩ program witness)
        ⟨flags, .base, spend.signatureChecker none none, some⟩ pk
        (evalList ⟨flags, .base, spend.signatureChecker none none, some⟩ [pushEncoding redeem] [])
      ↔ verifyScript flags spend (pushEncoding redeem) pk witness = .ok () := by
  have small : redeem.length ≤ 520 := by
    have := (Spend.witnessProgram_shape found).1
    omega
  rw [evalList_push small, nested_rule found lock p2sh active some]
  change Accepted _ ∧ RunsProgram _ _ _ redeem [] ↔ _
  rw [runsProgram_iff found]
  unfold ProgramRule TopTrue segwit
  simp

end BtcLean.Impl.ISA.Loop
