import BtcLean.Impl.ISA.Spend.LongestLeaf
import BtcLean.Impl.ISA.X86.CoreTapscriptEval
import BtcLean.Impl.ISA.X86.CoreTapscriptSpend

/-!
  # Taproot script-path spends on x86-64, with the tapscript run by the loop

  The run of the tapscript from the call of EvalScript is no longer a
  premise. At the call of ExecuteWitnessScript the execution data holds the
  leaf hash, the annex, the budget and no hash of the signed output, and the
  checker of the input names the objects of the spend. The general script
  loop then gives the result of the reference interpreter. The model bounds a
  script by 4000000 bytes, so one cost covers every leaf.

  Checked claims:
  * `EvalFrom.raise`: a run within a cost is a run within any larger cost.
  * `tapscriptFrom`: the state at the call of ExecuteWitnessScript gives the
    run of a tapscript from the call of EvalScript.
  * `runs_tapscript_loop`: with the TAPROOT flag VerifyWitnessProgram has the
    verdict of the reference rule for every script-path witness whose
    tapscripts make no number too long.
  * `runs_tapscript_every`: with the C++ exception runtime it has this verdict
    for every script-path witness.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapscript

open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Witness
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Script (ScriptError)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs : Word} {C : ExecuteCall} {items : List (List UInt8)}
  {need cost : Nat} {result : Except ScriptError (List (List UInt8))}

/-- A run within the cost `need` is a run within any larger cost. -/
theorem EvalFrom.raise (runs : EvalFrom p H lib S base start fs C items need result)
    (le : need ≤ cost) : EvalFrom p H lib S base start fs C items cost result := by
  intro mine k out cap rows u post world h kept same few short pc tls df top frame script next
  rw [show k + cost = k + (cost - need) + need by omega] at h
  exact runs world h kept same few short pc tls df top frame script fun v done =>
    next v { done with work := done.work.fewer }

end BtcLean.Impl.ISA.X86.CoreTapscript

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked Spending
open BtcLean.Impl.ISA.X86.CoreTapscript (EvalFrom TapLinked tapRule)
open BtcLean.Impl.ISA.X86.Interpreter (EvalCall TapEntry TapSigning Services Throwing Throws
  TimelockArgs tapscriptNeed tapscriptNeed_mono)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (Context CheckContext verifyWitnessProgramBy tapleafHash
  tapscriptLeafVersion witnessSerializedSize)
open BtcLean.Script.Sighash.Taproot (shaSingleOutput)
open BtcLean.Script.Taproot (annex? stripAnnex)
open BtcLean.Secp256k1 (Point)
open Core.SecpParse (Faithful)
open StackBlock (spots)
open Witness
open Spend (taproot_eq taprootBit)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs vec src back data table tx : Word} {C : ProgramCall}
  {P : SchnorrPlaces} {rows : List StackRow} {ctx : CheckContext} {input : TxIn}
  {out : TxOut} {flags : Script.Flags} {program code : List UInt8}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {annex : Option (List UInt8)} {weight : Nat} {items : List (List UInt8)} {v : State}

/-- The budget as the reference counts it. -/
private theorem budget_eq : BitVec.ofInt 64 ((weight : Int) + 50) = word weight + 50#64 := by
  rw [show (weight : Int) + 50 = ((weight + 50 : Nat) : Int) by push_cast; rfl,
    BitVec.ofInt_natCast]
  simp only [word, BitVec.ofNat_add]

/-- At the call of ExecuteWitnessScript the execution data and the objects of
the spend give the run of the tapscript `code` from the call of EvalScript. -/
theorem tapscriptFrom (services : Services p H lib S base encode pair)
    (cover : lib.Covers (XOnly.library p encode)) (spend : Spending p H lib S base P ctx input out)
    (timelock : TimelockArgs p H S base P.this table tx ctx)
    (world : ProgramSetting p H lib S base start fs C)
    (flagsIs : C.flags = Eval.Consensus.argument flags) (checkerIs : C.checker = P.this)
    (ready : TapReady v.mem C.sp annex code weight)
    (numbers : Script.eval flags .tapscript
        (ctx.spendChecker.signatureChecker annex (some (tapleafHash tapscriptLeafVersion code)))
        (weight + 50) code items = .error .invalidNumber → Throws p H lib S base) :
    EvalFrom p H lib S base v.mem fs (C.execute v.regs back data code 3) items
      (tapscriptNeed 5 code.length) (Script.eval flags .tapscript
        (ctx.spendChecker.signatureChecker annex (some (tapleafHash tapscriptLeafVersion code)))
        (weight + 50) code items) := by
  obtain ⟨tapData, -, init, budget, unset, few⟩ := ready
  have errIn : (C.err, 4) ∈ C.rest := by simp [ProgramCall.rest]
  have gap : Apart (C.sp + 528#64, 121) (C.err, 4) :=
    (world.fixed.apart _ errIn).mono
      (programShape.slots (os := [(528#64, 121)]) (by decide) _ (by simp [spots]))
  have even : (C.sp + 528#64).toNat % 16 = 0 := world.fixed.room.vector 528 (by decide)
  let c : Context := ⟨flags, .tapscript,
    ctx.spendChecker.signatureChecker annex (some (tapleafHash tapscriptLeafVersion code)), code⟩
  let σ := if ctx.index < ctx.tx.body.outputs.val.length then
    some (shaSingleOutput ctx.tx.body.outputs.val ctx.index) else none
  let E₀ : EvalCall := (C.execute v.regs back data code 3).tapEval v.regs [] σ
  have exec : E₀.exec = C.sp + 528#64 := rfl
  have objects : TapSigning p H lib S base v.mem E₀ P ctx input out annex
      (tapleafHash tapscriptLeafVersion code) c encode := by
    refine ⟨cover, rfl, checkerIs.symm, spend, by rw [exec]; omega, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · rw [exec]; exact tapData.marked
    · rw [exec, BitVec.add_assoc]; exact tapData.hash
    · rw [exec, BitVec.add_assoc]; exact tapData.checked
    · rw [exec, BitVec.add_assoc]; exact tapData.present
    · intro a is
      rw [exec, BitVec.add_assoc]
      exact tapData.digest a is
    · simp only [exec, BitVec.add_assoc, BitVec.reduceAdd, init]
      decide
  have tapped : TapEntry v.mem E₀ ((weight : Int) + 50) := by
    refine ⟨gap, ?_, fun _ _ => .inl ?_⟩
    · rw [exec, BitVec.add_assoc, budget_eq]
      exact budget
    · rw [exec, BitVec.add_assoc]
      exact unset
  have runs : EvalFrom p H lib S base v.mem fs (C.execute v.regs back data code 3) items
      (tapscriptNeed 5 code.length) (Script.eval flags .tapscript
        (ctx.spendChecker.signatureChecker annex (some (tapleafHash tapscriptLeafVersion code)))
        (weight + 50) code items) :=
    EvalFrom.of_tapscript (C := C.execute v.regs back data code 3) (c := c) services
      rfl flagsIs rfl (by simp [ProgramCall.execute]) rfl (checkerIs ▸ timelock) rfl rfl objects
      tapped rfl rfl rfl (by omega) (by omega) numbers
  exact fun {_ _ _ _ _ _ _} => runs

/-- The spend with a condition for each tapscript that stops at a number that
is too long. -/
private theorem tapscriptPath (services : Services p H lib S base encode pair)
    (cover : lib.Covers (XOnly.library p encode)) (spend : Spending p H lib S base P ctx input out)
    (timelock : TimelockArgs p H S base P.this table tx ctx) (tools : Committing p H S base)
    (tap : TapLinked p base) (input' : WitnessInput p H S base vec src rows)
    (size : program.length = 32) (on : flags.taproot = true)
    (two : 2 ≤ (stripAnnex (rows.map StackRow.bytes)).length)
    (numbers : ∀ (n : Nat) (row last : StackRow), stripAnnex (rows.map StackRow.bytes) =
        (rows.take n).map StackRow.bytes ++ [row.bytes, last.bytes] →
      Tapscript program last.bytes row.bytes →
      tapEval flags ctx (rows.map StackRow.bytes) row.bytes (stackItems (rows.take n)) =
        .error .invalidNumber → Throws p H lib S base) :
    Runs p H lib S base fs program (Eval.Consensus.argument flags) P.this vec
      (tapscriptNeed 5 (longest (rows.map StackRow.bytes)) + stackUnits rows)
      (verifyWitnessProgramBy flags ctx (rows.map StackRow.bytes) 1 program false) :=
  runs_tapscript services.sha services.compare cover services.faithful spend tools tap input' size
    on two fun n row last shape holds _ _ _ _ setting _ flags' checker ready =>
      fun {_ _ _ _ _ _ _} => EvalFrom.raise (tapscriptFrom services cover spend timelock setting
        flags' checker ready (numbers n row last shape holds))
          (tapscriptNeed_mono (Spend.leaf_longest shape))

/-- P2TR, script path with a tapscript, with no premise on the run of the
tapscript. With the TAPROOT flag VerifyWitnessProgram has the verdict of the
reference rule for every witness with at least two items besides the annex,
when the reference run of each tapscript it may run does not stop at a
number that is too long. -/
theorem runs_tapscript_loop (services : Services p H lib S base encode pair)
    (cover : lib.Covers (XOnly.library p encode)) (spend : Spending p H lib S base P ctx input out)
    (timelock : TimelockArgs p H S base P.this table tx ctx) (tools : Committing p H S base)
    (tap : TapLinked p base) (input' : WitnessInput p H S base vec src rows)
    (size : program.length = 32) (on : flags.taproot = true)
    (two : 2 ≤ (stripAnnex (rows.map StackRow.bytes)).length)
    (numbers : ∀ (n : Nat) (row last : StackRow), stripAnnex (rows.map StackRow.bytes) =
        (rows.take n).map StackRow.bytes ++ [row.bytes, last.bytes] →
      Tapscript program last.bytes row.bytes →
      tapEval flags ctx (rows.map StackRow.bytes) row.bytes (stackItems (rows.take n)) ≠
        .error .invalidNumber) :
    Runs p H lib S base fs program (Eval.Consensus.argument flags) P.this vec
      (tapscriptNeed 5 (longest (rows.map StackRow.bytes)) + stackUnits rows)
      (verifyWitnessProgramBy flags ctx (rows.map StackRow.bytes) 1 program false) :=
  tapscriptPath services cover spend timelock tools tap input' size on two
    fun n row last shape holds bad => absurd bad (numbers n row last shape holds)

/-- P2TR, script path. With the C++ exception runtime VerifyWitnessProgram has
the verdict of the reference rule for every witness with at least two items
besides the annex. -/
theorem runs_tapscript_every (throwing : Throwing p H F lib S base)
    (services : Services p H lib S base encode pair)
    (cover : lib.Covers (XOnly.library p encode)) (spend : Spending p H lib S base P ctx input out)
    (timelock : TimelockArgs p H S base P.this table tx ctx) (tools : Committing p H S base)
    (tap : TapLinked p base) (input' : WitnessInput p H S base vec src rows)
    (size : program.length = 32) (on : flags.taproot = true)
    (two : 2 ≤ (stripAnnex (rows.map StackRow.bytes)).length) :
    Runs p H lib S base fs program (Eval.Consensus.argument flags) P.this vec
      (tapscriptNeed 5 (longest (rows.map StackRow.bytes)) + stackUnits rows)
      (verifyWitnessProgramBy flags ctx (rows.map StackRow.bytes) 1 program false) :=
  tapscriptPath services cover spend timelock tools tap input' size on two
    fun _ _ _ _ _ _ => ⟨F, throwing⟩

end BtcLean.Impl.ISA.X86.CoreTaproot
