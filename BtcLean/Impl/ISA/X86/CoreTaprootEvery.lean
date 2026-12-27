import BtcLean.Impl.ISA.Spend.TapNumbers
import BtcLean.Impl.ISA.X86.CoreTaprootSupplies
import BtcLean.Impl.ISA.X86.CoreTapscriptLoop
import BtcLean.Impl.ISA.X86.WitnessEarly

/-!
  # VerifyWitnessProgram for every Taproot spend on x86-64

  A Taproot witness has at most one item besides the annex, or it has a tapscript and a
  control block. The two cases have separate proofs. This file joins them.

  Checked claims:
  * `VerifySpend.timelock`: the caller of VerifyScript gives the arguments of the timelock
    opcodes for every signature version.
  * `runs_active`: with the TAPROOT flag, the call that VerifyScript makes for a native
    version 1 program of 32 bytes has the verdict of the reference rule for every witness.
    A tapscript that makes a number too long needs the C++ exception runtime.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (TapNumbers)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked Spending
open BtcLean.Impl.ISA.X86.Interpreter (EvalCall Services Throws TimelockArgs
  tapscriptNeed tapscriptNeed_mono)
open BtcLean.Impl.ISA.X86.ScriptHash (VerifyCall VerifySpend)
open BtcLean.Impl.ISA.X86.Witness (ProgramRuns WitnessSpend runs_more runs_taproot)
open BtcLean.Script (CheckContext verifyWitnessProgramBy)
open BtcLean.Script.Taproot (stripAnnex)
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {fs table tx cache src : Word} {R : VerifyCall} {rows : List StackRow} {ctx : CheckContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {program : List UInt8} {P : SchnorrPlaces} {input : TxIn} {out : TxOut}
  {zero : Prop}

/-- The arguments of the timelock opcodes. -/
theorem _root_.BtcLean.Impl.ISA.X86.ScriptHash.VerifySpend.timelock
    (h : VerifySpend p H lib S base R table tx cache ctx flags) :
    TimelockArgs p H S base R.checker table tx ctx := by
  let E : EvalCall :=
    { sp := 0, g := fun _ => 0, back := 0, guard := 0, vec := 0, blocks := [], script := 0
      data := 0, code := [], flags := R.flags, checker := R.checker, version := 0, err := 0
      cursor := 0 }
  exact (h.eval (E := E) rfl rfl rfl).timelock

/-- The storage requests that suffice for a Taproot witness. -/
def requests (witness : List (List UInt8)) : Nat :=
  tapscriptNeed 5 (longest witness) + witnessUnits witness

/-- VerifyWitnessProgram has the verdict of the reference rule for every Taproot spend. If the
reference run of a tapscript stops at a number that is too long, the library needs the C++
exception runtime. -/
theorem runs_active (services : Services p H lib S base encode pair)
    (main : VerifySpend p H lib S base R table tx cache ctx flags)
    (spend : WitnessSpend p H lib S base R table tx cache src rows ctx zero)
    (tap : Supplies p H lib S base encode R.checker P ctx input out)
    (size : program.length = 32) (on : flags.taproot = true)
    (throws : ¬TapNumbers flags ctx R.items program → Throws p H lib S base) :
    ProgramRuns p H lib S base fs 1 false program R.flags R.checker R.witness
      (requests R.items) (verifyWitnessProgramBy flags ctx R.items 1 program false) := by
  have timelock := main.timelock
  rw [spend.items.symm] at throws
  rw [main.flagsArg, ← tap.same, ← spend.items, requests, ← stackUnits_items]
  rw [← tap.same] at timelock
  rcases Nat.lt_or_ge (stripAnnex (rows.map StackRow.bytes)).length 2 with key | key
  · exact fun {_ _ _ _ _} => runs_more (runs_taproot (runs_keySpend services.sha tap.cover
      services.faithful tap.spend spend.input size on (Nat.le_of_lt_succ key))) (Nat.zero_le _)
  · exact fun {_ _ _ _ _} => runs_taproot (runs_tapscript services.sha services.compare tap.cover
      services.faithful tap.spend tap.tools tap.linked spend.input size on key
      fun _ _ _ shape holds _ _ _ _ setting _ flags' checker ready =>
        fun {_ _ _ _ _ _ _} => CoreTapscript.EvalFrom.raise (tapscriptFrom services tap.cover
          tap.spend timelock setting flags' checker ready fun bad => throws fun numbers =>
            numbers _ _ _ shape holds bad) (tapscriptNeed_mono (Spend.leaf_longest shape)))

end BtcLean.Impl.ISA.X86.CoreTaproot
