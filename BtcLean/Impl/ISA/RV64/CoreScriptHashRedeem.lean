import BtcLean.Impl.ISA.RV64.CoreScriptHashThird

/-!
  # The rule for a script hash on RV64

  Checked claims:
  * Once the locking script is known to be a script hash, VerifyScript
    returns the verdict and the status of the reference rule.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (SimpleScript)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus hashRule)
open CoreSpend hiding Linked
open CoreEval
open BtcLean.Script (SpendContext)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {out out' table tx cache : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k cap cap' tokens : Nat} {rows init : List StackRow}
  {row : StackRow} {u : State} {post : State → Prop} {ctx : SpendContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- From the push-only test to the return. -/
theorem runHash (agrees : EvalAgrees) (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base start R)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (h : VerifyStage H S base start R mine (k + 23 * tokens + 1) u.mem (testCells R) out cap rows
      out' cap' (init ++ [row]) []) (site : VerifySite R.ruled (verifyEntry + 1162) u)
    (simple : SimpleScript tokens row.bytes) (few : init.length ≤ 1000)
    (none : flags.witness = true → Script.witnessProgram? row.bytes = none)
    (next : ∀ v, VerifyDone p H S base start R mine k
        (spendValue (hashRule flags ctx R.items R.sigCode row.bytes (stackItems init)))
        (spendStatus (hashRule flags ctx R.items R.sigCode row.bytes (stackItems init))) v →
      Served p lib post v) : Served p lib post u := by
  unfold hashRule at next
  refine afterPush fixed h site (by simp) (fun no v done => ?_) fun yes v site h => ?_
  · rw [no] at next
    exact next v { done with work := (Nat.add_assoc k _ 1 ▸ done.work).fewer }
  rw [yes] at next
  refine placeScript fixed h site fun v dst fill short h => ?_
  refine holdScript fixed h fill short fun v site end_ h held => ?_
  refine popElement fixed h held site end_ fun v site h held => ?_
  exact runRedeem agrees services fixed spend h held site simple few none next

end BtcLean.Impl.ISA.RV64.CoreScriptHash
