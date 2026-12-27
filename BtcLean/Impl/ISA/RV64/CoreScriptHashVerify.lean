import BtcLean.Impl.ISA.RV64.CoreVerifyTwoScripts

/-!
  # VerifyScript for script hash outputs on RV64

  Checked claims:
  * From its entry to its return VerifyScript has the verdict and the status
    of the reference rule, for every unlocking script and every redeem
    script whose opcodes have a proof.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (payToScriptHashScript)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus verify_hash legacyStacks_top
  scriptHash_empty)
open CoreSpend hiding Linked
open CoreEval
open BtcLean.Script (CheckContext verifyScriptBy)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {table tx cache : Word} {R : VerifyCall} {mine : List (Word × Nat)} {k n first need : Nat}
  {u : State} {post : State → Prop} {ctx : CheckContext} {flags : Script.Flags}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {hash : List UInt8}

/-- The storage requests that suffice for a spend. The unlocking script needs
`first` of them and leaves at most `n` elements. The redeem script needs
`need`. -/
def spendRequests (first n need : Nat) : Nat := scriptRequests (need + 1) (24 * 3) n first

/-- VerifyScript has the result of the reference rule. -/
theorem verifyScriptHash (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R)
    (spend : VerifySpend p H lib S base R table tx cache ctx flags) (p2sh : flags.p2sh = true)
    (entry : VerifyEntry p H S base R mine (k + spendRequests first n need) u)
    (lock : R.lockCode = payToScriptHashScript hash) (size : hash.length = 20)
    (runs : Runnable (Throws p H lib S base) .base flags ctx first R.sigCode [])
    (bound : ∀ stack, Script.eval flags .base (ctx.spendChecker.signatureChecker none none) 0
      R.sigCode [] =
      .ok stack → stack.length ≤ n) (few : n ≤ 1000)
    (redeem : RedeemRuns (Throws p H lib S base) flags ctx R.sigCode R.lockCode need)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (spendValue (verifyScriptBy flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScriptBy flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  have bare : Script.witnessProgram? R.lockCode = none :=
    lock ▸ Script.witnessProgram?_scriptHashScript hash
  have yes : Script.isPayToScriptHash R.lockCode = true :=
    lock ▸ Script.isPayToScriptHash_scriptHashScript size
  refine runBoth services fixed spend p2sh entry runs (fun stack ran => ⟨bound stack ran,
    runnable_simple (lock ▸ Spend.scriptHashScript_simple size)⟩) few
    (fun v out cap rows out' cap' rows' count done => ?_) next
  have ran := done.first
  have second := done.second
  rcases List.eq_nil_or_concat rows' with rfl | ⟨init, row, rfl⟩
  · rw [lock] at second
    exact absurd second (scriptHash_empty size _)
  have stage := done.stage
  rw [List.concat_eq_append] at ran second stage count
  have items : stackItems (init ++ [row]) = row.bytes :: stackItems init := by
    rw [stackItems, List.map_append, List.reverse_append]
    rfl
  rw [items] at ran second
  obtain ⟨third, plain⟩ := redeem row.bytes (stackItems init) (by
    rw [legacyStacks_top ran second, ite_eq_left done.top])
  rw [verify_hash p2sh bare yes ran second done.top plain] at next
  refine afterProgram fixed stage done.site (fun _ => bare) fun v site h => ?_
  refine afterHash fixed h site yes fun v site h => ?_
  exact runHash services fixed spend h site third (by
    rw [List.length_append, List.length_singleton] at count
    omega) plain next

end BtcLean.Impl.ISA.RV64.CoreScriptHash
