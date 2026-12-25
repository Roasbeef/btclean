import BtcLean.Impl.ISA.RV64.CoreScriptHashEnter
import BtcLean.Impl.ISA.RV64.CoreScriptHashLock

/-!
  # VerifyScript for script hash outputs on RV64

  Checked claims:
  * From its entry to its return VerifyScript has the verdict and the status
    of the reference rule, for every simple unlocking script and every
    simple redeem script.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (SimpleScript payToScriptHashScript eval_simple_length)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus flagMasks Redeemable
  verify_firstError)
open CoreSpend hiding Linked
open CoreEval
open BtcLean.Script (SpendContext verifyScript)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {table tx cache : Word} {R : VerifyCall} {mine : List (Word × Nat)} {k n tokens : Nat}
  {u : State} {post : State → Prop} {ctx : SpendContext} {flags : Script.Flags}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {hash : List UInt8}

/-- The variables of the prologue lie above the scratch space. -/
private theorem startAbove : Above R.cells := by
  unfold Above
  rw [cells_slots]
  decide

/-- The flag for push-only scripts is off. -/
private theorem pushFlag (flags : Script.Flags) :
    X86.Eval.Consensus.argument flags &&& 32#64 = 0 := by
  cases flags
  decide +revert +kernel

/-- The storage requests that suffice for an unlocking script of `n` tokens
and a redeem script of `tokens` tokens. -/
def verifyRequests (n tokens : Nat) : Nat := 23 * tokens + 1 + 23 * 3 + (n + 1) + 23 * n

/-- VerifyScript has the result of the reference rule. -/
theorem verifyScriptHash (agrees : EvalAgrees) (services : Services p H lib S base encode pair)
    (guards : lib.Covers (guardLibrary p))
    (fixed : VerifyFixed p H lib S base u.mem R)
    (spend : VerifySpend p H S base R table tx cache ctx flags) (p2sh : flags.p2sh = true)
    (entry : VerifyEntry p H S base R mine (k + verifyRequests n tokens) u)
    (lock : R.lockCode = payToScriptHashScript hash) (size : hash.length = 20)
    (simple : SimpleScript n R.sigCode) (few : n ≤ 1000)
    (redeem : Redeemable flags ctx R.sigCode R.lockCode tokens)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨on, -, -, plain⟩ := flagMasks flags
  have free := pushFlag flags
  rw [← spend.flagsArg] at on plain free
  rw [p2sh, ite_eq_left rfl] at on
  refine enterEval services.sha guards fixed entry free fun c pcC linkC regsC args h => ?_
  rw [verifyRequests, ← Nat.add_assoc] at h
  refine runScript agrees services fixed spend h pcC (mainRegs regsC).1 linkC args (by decide)
    (.inl rfl) (h.input fixed.sig (.inl rfl)) simple (by simp) plain
    (by rw [cells_slots]; decide) (by rw [cells_slots]; decide)
    fun v new cap1 rows1 back value status items _ h2 => ?_
  have regsV := backRegs regsC back mainOwn
  generalize first : Script.eval flags .base (ctx.signatureChecker Option.none Option.none) 0
    R.sigCode (stackItems []) = result at *
  change Script.eval _ _ _ _ _ [] = _ at first
  cases result with
  | error e =>
    rw [verify_firstError first] at next
    have linked := fixed.linked.work fixed.ses h2.work
    obtain ⟨pcU, g, m⟩ := v
    obtain rfl : pcU = verifyEntry + 224 := back.pc
    dsimp only at *
    obtain ⟨w, path, pcW, regsW, zero, same⟩ := firstFailed linked regsV value
    refine .code path (verifyExitFirst fixed (same.symm ▸ (h2.fewer (j :=
      23 * tokens + 1 + 23 * 3 + (n + 1)))) ⟨pcW, ?_⟩ (same ▸ status) next)
    exact joinRegs (headRegs (headRegs (headRegs regsW))) (List.forall_mem_singleton.mpr zero)
  | ok stack =>
    obtain rfl := items stack rfl
    have short := eval_simple_length simple (by simpa using by omega) first
    rw [stackItems_length, List.length_nil, Nat.zero_add] at short
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le short
    have h3 : VerifyStage H S base u.mem R mine (k + 23 * tokens + 1 + 23 * 3 + rows1.length + 1)
        v.mem R.cells new cap1 rows1 0 0 [] [] := by
      refine VerifyStage.fewer (j := j) ?_
      convert h2 using 1
      omega
    refine copyStack fixed h3 startAbove (by rw [cells_slots]; decide) on ⟨back.pc, regsV⟩ value
      fun w new' cap' copies site copied h => ?_
    exact runLock agrees services fixed spend p2sh lock size first redeem (h.forget fun v mem => by
      simp only [mainCells, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at mem ⊢
      tauto) site copied (by omega) next

end BtcLean.Impl.ISA.RV64.CoreScriptHash
