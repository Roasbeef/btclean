import BtcLean.Impl.ISA.RV64.CoreScriptHashEnter
import BtcLean.Impl.ISA.RV64.CoreScriptHashLock

/-!
  # The first two scripts in VerifyScript on RV64

  VerifyScript runs the unlocking script on an empty stack and the locking
  script on the result. This file follows both runs for any two scripts whose
  opcodes have a proof. What comes next depends on the form of the locking
  script.

  Checked claims:
  * If a script fails, or if the top element is false, the function returns
    with the verdict and the status of the reference rule.
  * Otherwise it goes on with the test for a witness program. The first
    vector holds the stack of the locking script and the copy holds the stack
    of the unlocking script.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus topTrue flagMasks verify_firstError
  verify_secondError verify_topFalse)
open CoreSpend hiding Linked
open CoreEval
open BtcLean.Script (CheckContext verifyScriptBy)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {out out' table tx cache : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k n need cap cap' unlock lock : Nat} {rows rows' : List StackRow}
  {u : State} {post : State → Prop} {ctx : CheckContext} {flags : Script.Flags}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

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

/-- The second script has left a true top element. The function goes on with
the test for a witness program. -/
structure TopReached (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (R : VerifyCall) (flags : Script.Flags) (ctx : CheckContext)
    (mine : List (Word × Nat)) (k : Nat) (out : Word) (cap : Nat) (rows : List StackRow)
    (out' : Word) (cap' : Nat) (rows' : List StackRow) (v : State) : Prop where
  /-- The stack of the unlocking script. -/
  first : Script.eval flags .base (ctx.spendChecker.signatureChecker none none) 0 R.sigCode [] =
    .ok (stackItems rows')
  /-- The stack of the locking script. -/
  second : Script.eval flags .base (ctx.spendChecker.signatureChecker none none) 0 R.lockCode
    (stackItems rows') = .ok (stackItems rows)
  /-- Its top element is true. -/
  top : topTrue (stackItems rows) = true
  /-- The objects of the function. -/
  stage : VerifyStage H S base start R mine k v.mem (mainCells R) out cap rows out' cap' rows' []
  /-- The registers. -/
  site : VerifySite R.tested (verifyEntry + 646) v

/-- The storage requests for an unlocking script that needs `unlock` of them
and leaves at most `n` elements, a locking script that needs `lock`, and
`need` requests after both. -/
def scriptRequests (need lock n unlock : Nat) : Nat := need + lock + (n + 1) + unlock

/-- The run of the unlocking script. The state after it does not depend on
the flags. -/
theorem runFirst (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R)
    (spend : VerifySpend p H lib S base R table tx cache ctx flags)
    (entry : VerifyEntry p H S base R mine (k + need + unlock) u)
    (runs : Runnable (Throws p H lib S base) .base flags ctx unlock R.sigCode [])
    (passed : ∀ v out cap rows, Script.eval flags .base
      (ctx.spendChecker.signatureChecker none none) 0
        R.sigCode [] = .ok (stackItems rows) →
      VerifySite R.main (verifyEntry + 224) v → v.regs 10 = 1 →
      VerifyStage H S base u.mem R mine (k + need) v.mem R.cells out cap rows 0 0 [] [] →
      Served p lib post v)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (spendValue (verifyScriptBy flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScriptBy flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨-, -, -, plain⟩ := flagMasks flags
  have free := pushFlag flags
  rw [← spend.flagsArg] at plain free
  refine enterEval services.sha services.guards fixed entry free fun c pcC linkC regsC args h => ?_
  refine runScript services fixed spend h pcC (mainRegs regsC).1 linkC args (by decide)
    (.inl rfl) (h.input fixed.sig (.inl rfl)) runs (by simp) plain
    (by rw [cells_slots]; decide) (by rw [cells_slots]; decide)
    fun v new cap1 rows1 back value status items _ h2 => ?_
  have regsV := backRegs regsC back mainOwn
  generalize ran : Script.eval flags .base (ctx.spendChecker.signatureChecker Option.none
    Option.none) 0
    R.sigCode (stackItems []) = result at *
  change Script.eval _ _ _ _ _ [] = _ at ran
  cases result with
  | error e =>
    rw [verify_firstError ran] at next
    have linked := fixed.linked.work fixed.ses h2.work
    obtain ⟨pcU, g, m⟩ := v
    obtain rfl : pcU = verifyEntry + 224 := back.pc
    dsimp only at *
    obtain ⟨w, path, pcW, regsW, zero, same⟩ := firstFailed linked regsV value
    refine .code path (verifyExitFirst fixed (same.symm ▸ (h2.fewer (j := need)))
      ⟨pcW, ?_⟩ (same ▸ status) next)
    exact joinRegs (headRegs (headRegs (headRegs regsW))) (List.forall_mem_singleton.mpr zero)
  | ok stack =>
    obtain rfl := items stack rfl
    exact passed v new cap1 rows1 ran ⟨back.pc, regsV⟩ value h2

/-- From the entry to the test for a witness program. -/
theorem runBoth (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R)
    (spend : VerifySpend p H lib S base R table tx cache ctx flags) (p2sh : flags.p2sh = true)
    (entry : VerifyEntry p H S base R mine (k + scriptRequests need lock n unlock) u)
    (runs : Runnable (Throws p H lib S base) .base flags ctx unlock R.sigCode [])
    (bound : ∀ stack, Script.eval flags .base (ctx.spendChecker.signatureChecker none none) 0
      R.sigCode [] =
      .ok stack → stack.length ≤ n ∧
        Runnable (Throws p H lib S base) .base flags ctx lock R.lockCode stack)
    (few : n ≤ 1000)
    (reached : ∀ v out cap rows out' cap' rows', rows'.length ≤ n →
      TopReached p H S base u.mem R flags ctx mine (k + need) out cap rows out' cap' rows' v →
      Served p lib post v)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (spendValue (verifyScriptBy flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScriptBy flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨on, -⟩ := flagMasks flags
  rw [← spend.flagsArg, p2sh, ite_eq_left rfl] at on
  rw [scriptRequests, ← Nat.add_assoc] at entry
  refine runFirst services fixed spend entry runs (fun v new cap1 rows1 ran site value h => ?_)
    next
  obtain ⟨short, runs'⟩ := bound _ ran
  rw [stackItems_length] at short
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le short
  have h3 : VerifyStage H S base u.mem R mine (k + need + lock + rows1.length + 1)
      v.mem R.cells new cap1 rows1 0 0 [] [] := by
    refine VerifyStage.fewer (j := j) ?_
    convert h using 1
    omega
  refine copyStack fixed h3 (by omega) startAbove (by rw [cells_slots]; decide) on site value
    fun w new' cap' copies site copied h => ?_
  have equal : stackItems copies = stackItems rows1 := congrArg List.reverse copied
  refine runLock services fixed spend rfl (fun _ => List.mem_cons_of_mem _) runs' ran
    (h.forget fun v mem => by
      simp only [mainCells, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at mem ⊢
      tauto) site (by omega) (fun x out cap rows second top stage site =>
        reached x out cap rows new' cap' copies ?_
          ⟨equal ▸ ran, equal ▸ second, top, stage, site⟩) next
  have count := congrArg List.length copied
  simp only [List.length_map] at count
  omega

end BtcLean.Impl.ISA.RV64.CoreScriptHash
