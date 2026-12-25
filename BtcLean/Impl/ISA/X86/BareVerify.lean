import BtcLean.Impl.ISA.X86.BareEnd
import BtcLean.Impl.ISA.X86.InterpreterEvery
import BtcLean.Impl.ISA.X86.ScriptHashVerify

/-!
  # VerifyScript for every legacy spend on x86-64

  A legacy spend has no witness program, neither in the locking script nor in
  the redeem script. Its scripts may use every opcode. The flags are those of
  any block, so the rule for a script hash and the witness rules may be off.

  Checked claims:
  * `verifyBare`: VerifyScript has the verdict and the status of the
    reference rule for every bare locking script.
  * `verifyLegacy`: so it has for every legacy spend, bare or with a script
    hash. The only spends left out are those for which the reference stops at
    a number that is too long.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Script (SpendContext verifyScript verifyLegacyStacks)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {fs table tx cache : Word} {R : VerifyCall} {mine : List (Word × Nat)}
  {k n first cost : Nat} {u : State} {post : State → Prop} {ctx : SpendContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64}

/-- The slots of the variables without a copy of the stack. -/
private theorem plainSlots : cellSlots (plainCells R) = mainSlots := by
  change (24#64, 4) :: (56#64, 8) :: cellSlots R.cells = _
  rw [cells_slots]
  rfl

/-- The witness flag is off. -/
private theorem witnessOff (spend : VerifySpend p H S base R table tx cache ctx flags) :
    witnessFlag R.flags = 0 ↔ flags.witness = false := by
  obtain ⟨-, on, -⟩ := flagMasks flags
  rw [witnessFlag, spend.flagsArg, on]
  cases flags.witness <;> decide

/-- VerifyScript has the result of the reference rule if the locking script is
neither a witness program nor a script hash under the flags. -/
theorem verifyBare (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (needs : flags.witness = true → flags.p2sh = true)
    (entry : VerifyEntry p H S base fs R mine (k + runRequests 0 cost n first) u)
    (plain : flags.witness = true → Script.witnessProgram? R.lockCode = none)
    (bare : flags.p2sh = false ∨ Script.isPayToScriptHash R.lockCode = false)
    (runs : Runnable .base flags ctx first R.sigCode [])
    (bound : ∀ stack, Script.eval flags .base (ctx.signatureChecker none none) 0 R.sigCode [] =
      .ok stack → stack.length ≤ n) (few : n ≤ 1000)
    (locks : ∀ stack, Script.eval flags .base (ctx.signatureChecker none none) 0 R.sigCode [] =
      .ok stack → Runnable .base flags ctx cost R.lockCode stack)
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨on, -, clean, -⟩ := flagMasks flags
  rw [← spend.flagsArg] at on clean
  cases p2sh : flags.p2sh with
  | true =>
    rw [p2sh] at bare
    refine runBoth services fixed spend p2sh entry runs bound few locks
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
    rw [runRequests, Nat.zero_add] at entry
    have entry' : VerifyEntry p H S base fs R mine (k + (0 + cost) + first) u := by
      refine { entry with work := HeapWork.fewer (n := n + 1) ?_ }
      convert entry.work using 1
      omega
    refine runFirst services fixed spend entry' runs
      (fun v out cap rows ran pc tls df r4 r5 r15 value h => ?_) next
    have short := bound _ ran
    rw [stackItems_length] at short
    obtain ⟨pcU, r, f, m, fsU⟩ := v
    dsimp only at *
    subst pc tls
    obtain ⟨-, t, path, pcT, tlsT, t4, t5, t15, same⟩ := firstPlain (f := f) (fs := fsU)
      (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses (by decide)) r4 r5 value
      (h.cells (88#64, 4, R.flags) (by simp [startCells, VerifyCall.cells])) (by simpa using on)
    have h1 : VerifyStage H S base u.mem R mine (k + (0 + cost)) (storeLE 4 m (R.sp + 24#64) 0)
        ((24#64, 4, 0) :: startCells R) out cap rows 0 0 [] [] :=
      h.put fixed 24#64 4 (fun m a => (StackReads.four ..).trans (by decide)) (by decide)
        (by decide) (by
          change ∀ z ∈ (56#64, 8) :: cellSlots R.cells, _
          rw [cells_slots]
          decide)
    rw [← same, ← Nat.add_assoc] at h1
    refine .code path (runLock services fixed spend plainSlots (fun _ => List.mem_cons_of_mem _)
      (locks _ ran) ran h1 ⟨pcT, tlsT, path.direction.trans df, t4, t5, t15.trans r15⟩
      (by omega) (fun x out cap rows1 second top stage site _ _ => ?_) next)
    rw [verify_bare plain bare ran second top, witnessRule, old] at next
    exact afterPlain fixed stage site ((witnessOff spend).mpr old) clean next

/-- The storage requests that suffice for a legacy spend. Every opcode needs
at most 402 of them, the redeem script has at most 520 bytes, and a stack has
at most 1000 elements. -/
def legacyRequests (sig lock : List UInt8) : Nat :=
  runRequests (403 * 520 + 1) (403 * lock.length) 1000 (403 * sig.length)

/-- Fewer requests are needed than the entry allows. -/
private theorem entryFewer {j : Nat} (entry : VerifyEntry p H S base fs R mine (k + n) u)
    (le : j ≤ n) : VerifyEntry p H S base fs R mine (k + j) u := by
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
    (fixed : VerifyFixed p H lib S base u.mem fs R)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (needs : flags.witness = true → flags.p2sh = true)
    (entry : VerifyEntry p H S base fs R mine (k + legacyRequests R.sigCode R.lockCode) u)
    (plain : flags.witness = true → Script.witnessProgram? R.lockCode = none)
    (inner : flags.witness = true → Script.isPayToScriptHash R.lockCode = true →
      ∀ code rest, verifyLegacyStacks flags (ctx.signatureChecker none none) R.sigCode
        R.lockCode = .ok (code :: rest) → Script.witnessProgram? code = none)
    (numbers : verifyScript flags ctx R.sigCode R.lockCode R.items ≠
      .error (.script .invalidNumber))
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  have runs : Runnable .base flags ctx (403 * R.sigCode.length) R.sigCode [] :=
    runnable_all everyRuns fun bad => numbers (verify_firstError bad)
  have bound (stack : List (List UInt8)) (ran : Script.eval flags .base
      (ctx.signatureChecker Option.none Option.none) 0 R.sigCode [] = .ok stack) :
      stack.length ≤ 1000 := Script.Interpreter.eval_stackCount_le (by simp) ran
  have locks (stack : List (List UInt8)) (ran : Script.eval flags .base
      (ctx.signatureChecker Option.none Option.none) 0 R.sigCode [] = .ok stack) :
      Runnable .base flags ctx (403 * R.lockCode.length) R.lockCode stack :=
    runnable_all everyRuns fun bad => numbers (verify_secondError ran bad)
  by_cases hash : flags.p2sh = true ∧ Script.isPayToScriptHash R.lockCode = true
  · obtain ⟨p2sh, yes⟩ := hash
    obtain ⟨h20, size, lock⟩ := scriptHash_form yes
    have length : R.lockCode.length = 23 := by simp [lock, Spend.payToScriptHashScript, size]
    refine verifyScriptHash (need := 403 * 520) services fixed spend p2sh (entryFewer entry (by
      rw [legacyRequests, spendRequests, runRequests, runRequests, length]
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
    refine runnableMore (runnable_all everyRuns fun bad => numbers ?_) (Nat.mul_le_mul_left 403
      short)
    rw [verify_hash p2sh (lock ▸ Script.witnessProgram?_scriptHashScript h20) yes ran second top
      fun active => inner active yes code rest whole, hashRule, push, redeemRule, bad]
    rfl
  · refine verifyBare services fixed spend needs (entryFewer entry (by
      rw [legacyRequests, runRequests, runRequests]
      omega)) plain ?_ runs bound le_rfl locks next
    simpa [Classical.or_iff_not_imp_left] using hash

end BtcLean.Impl.ISA.X86.ScriptHash
