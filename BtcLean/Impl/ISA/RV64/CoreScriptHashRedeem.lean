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
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus topTrue hashRule hashWith)
open CoreSpend hiding Linked
open CoreEval
open BtcLean.Script (CheckContext SpendError verifyLegacyStacks)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {out out' table tx cache : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k cap cap' need rest : Nat} {rows init : List StackRow}
  {row : StackRow} {u : State} {post : State → Prop} {ctx : CheckContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {last : Except SpendError Unit}

/-- The condition on the redeem script. It is the top element that the locking
script accepts. If the unlocking script only pushes data, EvalScript has to
run the redeem script like the reference with `need` storage requests. It is
not a witness program. -/
def RedeemRuns (long : Prop) (flags : Script.Flags) (ctx : CheckContext) (sig lock : List UInt8)
    (need : Nat) : Prop :=
  ∀ code rest, verifyLegacyStacks flags (ctx.spendChecker.signatureChecker none none) sig lock =
      .ok (code :: rest) →
    (Script.isPushOnly sig = true → Runnable long .base flags ctx need code rest) ∧
      (flags.witness = true → Script.witnessProgram? code = none)

/-- From the push-only test to the return, for any end after a true top. -/
theorem runHashWith (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base start R)
    (spend : VerifySpend p H lib S base R table tx cache ctx flags)
    (h : VerifyStage H S base start R mine (k + rest + need + 1) u.mem (testCells R) out cap rows
      out' cap' (init ++ [row]) []) (site : VerifySite R.ruled (verifyEntry + 1162) u)
    (runs : Script.isPushOnly R.sigCode = true →
      Runnable (Throws p H lib S base) .base flags ctx need row.bytes (stackItems init))
    (few : init.length ≤ 1000)
    (ends : ∀ stack, Script.eval flags .base (ctx.spendChecker.signatureChecker none none) 0
      row.bytes
      (stackItems init) = .ok stack → topTrue stack = true →
      RedeemEnds p H lib S base start R row.bytes stack last rest)
    (next : ∀ v, VerifyDone p H S base start R mine k
        (spendValue (hashWith last flags ctx R.sigCode row.bytes (stackItems init)))
        (spendStatus (hashWith last flags ctx R.sigCode row.bytes (stackItems init))) v →
      Served p lib post v) : Served p lib post u := by
  unfold hashWith at next
  refine afterPush fixed h site (by simp) (fun no v done => ?_) fun yes v site h => ?_
  · rw [no] at next
    refine next v { done with work := HeapWork.fewer (n := rest + need + 1) ?_ }
    simpa only [Nat.add_assoc] using done.work
  rw [yes] at next
  refine placeScript fixed h site fun v dst fill short h => ?_
  refine holdScript fixed h fill short fun v site end_ h held => ?_
  refine popElement fixed h held site end_ fun v site h held => ?_
  exact runRedeemWith services fixed spend h held site (runs yes) few ends next

/-- From the push-only test to the return, for a redeem script that is not a
witness program. -/
theorem runHash (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base start R)
    (spend : VerifySpend p H lib S base R table tx cache ctx flags)
    (h : VerifyStage H S base start R mine (k + need + 1) u.mem (testCells R) out cap rows
      out' cap' (init ++ [row]) []) (site : VerifySite R.ruled (verifyEntry + 1162) u)
    (runs : Script.isPushOnly R.sigCode = true →
      Runnable (Throws p H lib S base) .base flags ctx need row.bytes (stackItems init))
    (few : init.length ≤ 1000)
    (none : flags.witness = true → Script.witnessProgram? row.bytes = none)
    (next : ∀ v, VerifyDone p H S base start R mine k
        (spendValue (hashRule flags ctx R.items R.sigCode row.bytes (stackItems init)))
        (spendStatus (hashRule flags ctx R.items R.sigCode row.bytes (stackItems init))) v →
      Served p lib post v) : Served p lib post u :=
  runHashWith (rest := 0) services fixed spend h site runs few
    (fun stack _ _ => witnessEnds fixed spend none stack) next

end BtcLean.Impl.ISA.RV64.CoreScriptHash
