import BtcLean.Impl.ISA.RV64.CoreBareEnd
import BtcLean.Impl.ISA.RV64.CoreScriptHashVerify

/-!
  # VerifyScript for every legacy spend on RV64

  A legacy spend has no witness program in the locking script and none in the
  redeem script, or the witness flag is off.

  Checked claims:
  * VerifyScript has the verdict and the status of the reference rule for any
    unlocking script and any locking script that is not a script hash. This
    also holds if the P2SH flag is off.
  * If every opcode has a proof, the same holds for every legacy spend, with
    any redeem script. The one exception is a script that reads an invalid
    number.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus topTrue flagMasks verify_bare
  verify_firstError verify_secondError verify_hash witnessRule hashRule redeemRule scriptHash_form
  legacyStacks_top)
open CoreSpend hiding Linked
open CoreEval
open BtcLean.Script (SpendContext verifyScript verifyLegacyStacks)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {table tx cache : Word} {R : VerifyCall} {mine : List (Word × Nat)}
  {k n unlock cost price : Nat} {u : State} {post : State → Prop} {ctx : SpendContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64}

/-- The witness flag is off. -/
private theorem witnessOff (spend : VerifySpend p H S base R table tx cache ctx flags) :
    witnessFlag R.flags = 0 ↔ flags.witness = false := by
  obtain ⟨-, on, -⟩ := flagMasks flags
  rw [witnessFlag, spend.flagsArg, on]
  cases flags.witness <;> decide

/-- VerifyScript has the result of the reference rule if the locking script is
neither a witness program nor a script hash under the flags. -/
theorem verifyBare (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (needs : flags.witness = true → flags.p2sh = true)
    (entry : VerifyEntry p H S base R mine (k + scriptRequests 0 cost n unlock) u)
    (plain : flags.witness = true → Script.witnessProgram? R.lockCode = none)
    (bare : flags.p2sh = false ∨ Script.isPayToScriptHash R.lockCode = false)
    (runs : Runnable .base flags ctx unlock R.sigCode [])
    (bound : ∀ stack, Script.eval flags .base (ctx.signatureChecker none none) 0 R.sigCode [] =
      .ok stack → stack.length ≤ n) (few : n ≤ 1000)
    (locks : ∀ stack, Script.eval flags .base (ctx.signatureChecker none none) 0 R.sigCode [] =
      .ok stack → Runnable .base flags ctx cost R.lockCode stack)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨on, -, clean, -⟩ := flagMasks flags
  rw [← spend.flagsArg] at on clean
  cases p2sh : flags.p2sh with
  | true =>
    rw [p2sh] at bare
    refine runBoth services fixed spend p2sh entry runs
      (fun stack ran => ⟨bound stack ran, locks stack ran⟩) few
      (fun v out cap rows out' cap' rows' _ done => ?_) next
    rw [verify_bare plain (.inr (bare.resolve_left (by decide))) done.first done.second
      done.top, witnessRule] at next
    refine afterBare fixed done.stage done.site
      (fun active => plain (by
        rw [ne_eq, witnessOff spend] at active
        simpa using active))
      (bare.resolve_left (by decide)) clean (fun fine v done => next v ?_)
      fun active some v done => next v ?_
    · have accept : (flags.witness && !R.items.isEmpty) = false := by
        rcases fine with off | empty
        · simp [(witnessOff spend).mp off]
        · simp [empty]
      rw [accept]
      exact done
    · have reject : (flags.witness && !R.items.isEmpty) = true := by
        rw [ne_eq, witnessOff spend] at active
        simp [Bool.not_eq_false _ ▸ active, some]
      rw [reject]
      exact done
  | false =>
    have old : flags.witness = false := by
      cases active : flags.witness
      · rfl
      · exact absurd ((needs active).symm.trans p2sh) (by decide)
    rw [p2sh] at on
    have entry' : VerifyEntry p H S base R mine (k + (0 + cost) + unlock) u := by
      refine { entry with work := HeapWork.fewer (n := n + 1) ?_ }
      convert entry.work using 1
      unfold scriptRequests
      omega
    refine runFirst services fixed spend entry' runs
      (fun v out cap rows ran site value h => ?_) next
    have short := bound _ ran
    rw [stackItems_length] at short
    obtain ⟨pcU, r, m⟩ := v
    obtain rfl : pcU = verifyEntry + 224 := site.pc
    dsimp only at *
    obtain ⟨t, path, pcT, regsT, same⟩ := firstPlain (fixed.linked.work fixed.ses h.work)
      (fixed.frame.room fixed.ses) site.regs value (by simpa using on)
    have h1 : VerifyStage H S base u.mem R mine (k + (0 + cost)) (storeLE 8 m (R.sp + 8#64) 0)
        (plainCells R) out cap rows 0 0 [] [] :=
      h.put fixed 8#64 8 (fun m a => X86.StackReads.eight ..) (by decide) (by decide) (by
        rw [cells_slots]
        decide)
    rw [← same, ← Nat.add_assoc] at h1
    refine .code path (runLock services fixed spend plain_slots (fun _ => List.mem_cons_of_mem _)
      (locks _ ran) ran h1 ⟨pcT, regsT⟩ (by omega) (fun x out cap rows1 second top stage site => ?_)
      next)
    rw [verify_bare plain bare ran second top, witnessRule, old] at next
    exact afterPlain fixed stage site ((witnessOff spend).mpr old) clean next

/-- The storage requests that suffice for a legacy spend if every opcode needs
at most `price` of them. The redeem script has at most 520 bytes, and a stack
has at most 1000 elements. The locking script gets a few requests more, which
covers the bound for the script hash form. -/
def legacyRequests (price : Nat) (sig lock : List UInt8) : Nat :=
  scriptRequests ((price + 1) * 520 + 1) ((price + 4) * lock.length) 1000
    ((price + 1) * sig.length)

/-- Fewer requests are needed than the entry allows. -/
private theorem entryFewer {j : Nat} (entry : VerifyEntry p H S base R mine (k + n) u)
    (le : j ≤ n) : VerifyEntry p H S base R mine (k + j) u := by
  refine { entry with work := HeapWork.fewer (n := n - j) ?_ }
  rw [show k + j + (n - j) = k + n by omega]
  exact entry.work

/-- A larger bound on the storage requests is also a bound. -/
private theorem runnableMore {need more : Nat} {code : List UInt8} {stack : List (List UInt8)}
    (runs : Runnable .base flags ctx need code stack) (le : need ≤ more) :
    Runnable .base flags ctx more code stack :=
  have ⟨P, cost, each, covered, fine⟩ := runs
  ⟨P, cost, each, covered.more _ le, fine⟩

/-- VerifyScript has the result of the reference rule for every legacy
spend. -/
theorem verifyLegacy (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (needs : flags.witness = true → flags.p2sh = true) (table : ∀ op, OpcodeRuns price op)
    (entry : VerifyEntry p H S base R mine (k + legacyRequests price R.sigCode R.lockCode) u)
    (plain : flags.witness = true → Script.witnessProgram? R.lockCode = none)
    (inner : flags.witness = true → Script.isPayToScriptHash R.lockCode = true →
      ∀ code rest, verifyLegacyStacks flags (ctx.signatureChecker none none) R.sigCode
        R.lockCode = .ok (code :: rest) → Script.witnessProgram? code = none)
    (numbers : verifyScript flags ctx R.sigCode R.lockCode R.items ≠
      .error (.script .invalidNumber))
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  have runs : Runnable .base flags ctx ((price + 1) * R.sigCode.length) R.sigCode [] :=
    runnable_all table fun bad => numbers (verify_firstError bad)
  have bound (stack : List (List UInt8)) (ran : Script.eval flags .base
      (ctx.signatureChecker Option.none Option.none) 0 R.sigCode [] = .ok stack) :
      stack.length ≤ 1000 := Script.Interpreter.eval_stackCount_le (by simp) ran
  have locks (stack : List (List UInt8)) (ran : Script.eval flags .base
      (ctx.signatureChecker Option.none Option.none) 0 R.sigCode [] = .ok stack) :
      Runnable .base flags ctx ((price + 1) * R.lockCode.length) R.lockCode stack :=
    runnable_all table fun bad => numbers (verify_secondError ran bad)
  by_cases hash : flags.p2sh = true ∧ Script.isPayToScriptHash R.lockCode = true
  · obtain ⟨p2sh, yes⟩ := hash
    obtain ⟨h20, size, lock⟩ := scriptHash_form yes
    have length : R.lockCode.length = 23 := by simp [lock, Spend.payToScriptHashScript, size]
    refine verifyScriptHash (need := (price + 1) * 520) services fixed spend p2sh
      (entryFewer entry (by
        rw [legacyRequests, spendRequests, scriptRequests, scriptRequests, length,
          Nat.add_mul _ 4]
        omega)) lock size runs bound le_rfl (fun code rest legacy => ⟨fun push => ?_,
        fun active => inner active yes code rest legacy⟩) next
    cases ran : Script.eval flags .base (ctx.signatureChecker Option.none Option.none) 0
        R.sigCode [] with
    | error e => simp [verifyLegacyStacks, ran] at legacy
    | ok stack =>
    cases second : Script.eval flags .base (ctx.signatureChecker Option.none Option.none) 0
        R.lockCode stack with
    | error e => simp [verifyLegacyStacks, ran, second] at legacy
    | ok rows =>
    have whole := legacy
    rw [legacyStacks_top ran second] at legacy
    split at legacy
    case isFalse => cases legacy
    case isTrue top =>
    obtain rfl := Except.ok.inj legacy
    have short := (Script.Interpreter.eval_fits (by simp) (by simp) ran).2 code List.mem_cons_self
    refine runnableMore (runnable_all table fun bad => numbers ?_) (Nat.mul_le_mul_left (price + 1)
      short)
    rw [verify_hash p2sh (lock ▸ Script.witnessProgram?_scriptHashScript h20) yes ran second top
      fun active => inner active yes code rest whole, hashRule, push, redeemRule, bad]
    rfl
  · refine verifyBare services fixed spend needs (entryFewer entry (by
      have := Nat.mul_le_mul_right R.lockCode.length (show price + 1 ≤ price + 4 by omega)
      rw [legacyRequests, scriptRequests, scriptRequests]
      omega)) plain ?_ runs bound le_rfl locks next
    simpa [Classical.or_iff_not_imp_left] using hash

end BtcLean.Impl.ISA.RV64.CoreScriptHash
