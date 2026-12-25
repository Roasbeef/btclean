import BtcLean.Impl.ISA.X86.ScriptHashThird

/-!
  # The rule for a script hash on x86-64

  Checked claims:
  * Once the locking script is known to be a script hash, VerifyScript
    returns the verdict and the status of the reference rule.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (SimpleScript)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Script (SpendContext SpendError)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs out out' table tx cache : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k cap cap' tokens : Nat} {rows init : List StackRow}
  {row : StackRow} {u : State} {post : State → Prop} {ctx : SpendContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {last : Except SpendError Unit} {need : Nat}

/-- The rule for a script hash, if the call ends with `last` after a true top
of the redeem script. -/
def hashWith (last : Except SpendError Unit) (flags : Script.Flags) (ctx : SpendContext)
    (sig code : List UInt8) (rest : List (List UInt8)) : Except SpendError Unit :=
  if Script.isPushOnly sig then redeemWith last flags ctx code rest else .error .sigPushOnly

/-- From the push-only test to the return, for any end after a true top. -/
theorem runHashWith (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base start fs R)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (h : VerifyStage H S base start R mine (k + need + 23 * tokens + 1) u.mem (testCells R) out
      cap rows out' cap' (init ++ [row]) []) (site : RunSite fs R (verifyEntry + 2104) u)
    (simple : SimpleScript tokens row.bytes) (few : init.length ≤ 1000)
    (ends : ∀ stack, Script.eval flags .base (ctx.signatureChecker none none) 0 row.bytes
      (stackItems init) = .ok stack →
      RedeemEnds p H lib S base start fs R row.bytes stack last need)
    (next : ∀ v, VerifyDone p H S base start fs R mine k
        (spendValue (hashWith last flags ctx R.sigCode row.bytes (stackItems init)))
        (spendStatus (hashWith last flags ctx R.sigCode row.bytes (stackItems init))) v →
      Served p lib post v) : Served p lib post u := by
  unfold hashWith at next
  refine afterPush fixed h site (by simp) (fun no v done => ?_) fun yes v site r14 r6 h => ?_
  · rw [no] at next
    refine next v { done with work := HeapWork.fewer (n := need + 23 * tokens + 1) ?_ }
    simpa only [Nat.add_assoc] using done.work
  rw [yes] at next
  have top : out' + word (24 * (init ++ [row]).length) =
      out' + word (24 * init.length) + 24#64 := by
    rw [List.length_append, List.length_singleton, Nat.mul_add, ← Counts.add, BitVec.add_assoc]
  refine placeScript fixed h site r14 (r6.trans top) fun v dst fill h => ?_
  obtain ⟨-, -, -, small, read, bytes⟩ := h.element fixed (i := init.length) (by simp)
  have elem := h.stack.rows init.length (by simp)
  simp only [List.getElem_concat_length] at small read bytes elem
  refine holdScript fixed h fill small read bytes (fun some => ?_) fun v site r14 r6 h held => ?_
  · obtain ⟨b, mem, part⟩ := elem.inside some
    exact ⟨b, row_block (by simp) mem, part⟩
  refine popElement fixed h held site r6 fun v site r14' h held => ?_
  exact runRedeemWith services fixed spend h held site (r14'.trans r14) simple few ends next

/-- From the push-only test to the return, for a redeem script that is not a
witness program. -/
theorem runHash (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base start fs R)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (h : VerifyStage H S base start R mine (k + 23 * tokens + 1) u.mem (testCells R) out cap rows
      out' cap' (init ++ [row]) []) (site : RunSite fs R (verifyEntry + 2104) u)
    (simple : SimpleScript tokens row.bytes) (few : init.length ≤ 1000)
    (none : flags.witness = true → Script.witnessProgram? row.bytes = none)
    (next : ∀ v, VerifyDone p H S base start fs R mine k
        (spendValue (hashRule flags ctx R.items R.sigCode row.bytes (stackItems init)))
        (spendStatus (hashRule flags ctx R.items R.sigCode row.bytes (stackItems init))) v →
      Served p lib post v) : Served p lib post u :=
  runHashWith (need := 0) services fixed spend h site simple few
    (fun stack _ => witnessEnds fixed spend none stack) next

end BtcLean.Impl.ISA.X86.ScriptHash
