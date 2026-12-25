import BtcLean.Impl.ISA.RV64.CoreScriptHashVerify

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
open BtcLean.Script (SpendContext verifyScript)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {out out' table tx cache : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k n need cap cap' unlock lock : Nat} {rows rows' : List StackRow}
  {u : State} {post : State → Prop} {ctx : SpendContext} {flags : Script.Flags}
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
    (R : VerifyCall) (flags : Script.Flags) (ctx : SpendContext)
    (mine : List (Word × Nat)) (k : Nat) (out : Word) (cap : Nat) (rows : List StackRow)
    (out' : Word) (cap' : Nat) (rows' : List StackRow) (v : State) : Prop where
  /-- The stack of the unlocking script. -/
  first : Script.eval flags .base (ctx.signatureChecker none none) 0 R.sigCode [] =
    .ok (stackItems rows')
  /-- The stack of the locking script. -/
  second : Script.eval flags .base (ctx.signatureChecker none none) 0 R.lockCode
    (stackItems rows') = .ok (stackItems rows)
  /-- Its top element is true. -/
  top : topTrue (stackItems rows) = true
  /-- The objects of the function. -/
  stage : VerifyStage H S base start R mine k v.mem (mainCells R) out cap rows out' cap' rows' []
  /-- The registers. -/
  site : VerifySite R.tested (verifyEntry + 646) v

/-- From the second call to the test for a witness program. -/
theorem runSecond (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base start R)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (runs : Runnable .base flags ctx lock R.lockCode (stackItems rows))
    (first : Script.eval flags .base (ctx.signatureChecker none none) 0 R.sigCode [] =
      .ok (stackItems rows))
    (h : VerifyStage H S base start R mine (k + need + lock) u.mem (mainCells R) out cap rows
      out' cap' rows' [])
    (site : VerifySite R.main (verifyEntry + 254) u)
    (copied : rows'.map StackRow.bytes = rows.map StackRow.bytes) (few : rows.length ≤ 1000)
    (reached : ∀ v out cap rows, TopReached p H S base start R flags ctx mine (k + need) out cap
      rows out' cap' rows' v → Served p lib post v)
    (next : ∀ v, VerifyDone p H S base start R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  have equal : stackItems rows' = stackItems rows := congrArg List.reverse copied
  obtain ⟨-, -, -, plain⟩ := flagMasks flags
  rw [← spend.flagsArg] at plain
  have sub : ∀ v ∈ R.cells, v ∈ mainCells R := fun v mem => List.mem_cons_of_mem _ mem
  refine prepareLock services fixed h site fun c regsC pcC linkC args h1 => ?_
  refine runScript services fixed spend h1 pcC (mainRegs regsC).1 linkC args (by decide)
    (.inr (.inl rfl)) (h1.input fixed.lock (.inr (.inl rfl))) runs few
    plain (by rw [main_slots]; decide) (by rw [main_slots]; decide)
    fun v new cap1 rows1 back value status items _ h2 => ?_
  have regsV := backRegs regsC back mainOwn
  obtain ⟨pcU, g, m1⟩ := v
  obtain rfl : pcU = verifyEntry + 328 := back.pc
  dsimp only at *
  have linked := fixed.linked.work fixed.ses h2.work
  generalize second : Script.eval flags .base (ctx.signatureChecker Option.none Option.none) 0
    R.lockCode (stackItems rows) = result at *
  cases result with
  | error e =>
    rw [verify_secondError first second] at next
    exact leaveFailed (u := ⟨verifyEntry + 328, g, m1⟩) fixed (h2.fewer (j := need)) sub
      ⟨rfl, regsV⟩ value status next
  | ok stack =>
    obtain rfl := items stack rfl
    obtain ⟨w, path2, pcW, regsW, same⟩ := lockPassed linked regsV value
    refine .code path2 ?_
    rw [← same] at h2
    obtain ⟨a, bytes, truth, facts⟩ := h2.top fixed
    have fits := h2.stack.fits
    have small := h2.stack.small
    obtain ⟨pcU, g', m2⟩ := w
    dsimp only at *
    subst pcW same
    obtain ⟨t, path3, pcT, regsT, same⟩ := topTest linked room regsW h2.stackBounds.1
      h2.stackBounds.2.1 (by omega) facts
    refine .code path3 ?_
    rw [← same] at h2
    by_cases top : topTrue (stackItems rows1) = true
    · rw [ite_eq_left (truth.mp top)] at pcT
      exact reached t new cap1 rows1 ⟨equal ▸ first, equal ▸ second, top, h2, pcT, regsT⟩
    · rw [ite_eq_right (mt truth.mpr top)] at pcT
      rw [verify_topFalse first second (by simpa using top)] at next
      exact leaveFalse fixed (h2.fewer (j := need)) sub mainAbove ⟨pcT, regsT⟩ next

/-- The storage requests for an unlocking script that needs `unlock` of them
and leaves at most `n` elements, a locking script that needs `lock`, and
`need` requests after both. -/
def scriptRequests (need lock n unlock : Nat) : Nat := need + lock + (n + 1) + unlock

/-- From the entry to the test for a witness program. -/
theorem runBoth (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem R)
    (spend : VerifySpend p H S base R table tx cache ctx flags) (p2sh : flags.p2sh = true)
    (entry : VerifyEntry p H S base R mine (k + scriptRequests need lock n unlock) u)
    (runs : Runnable .base flags ctx unlock R.sigCode [])
    (bound : ∀ stack, Script.eval flags .base (ctx.signatureChecker none none) 0 R.sigCode [] =
      .ok stack → stack.length ≤ n ∧ Runnable .base flags ctx lock R.lockCode stack)
    (few : n ≤ 1000)
    (reached : ∀ v out cap rows out' cap' rows', rows'.length ≤ n →
      TopReached p H S base u.mem R flags ctx mine (k + need) out cap rows out' cap' rows' v →
      Served p lib post v)
    (next : ∀ v, VerifyDone p H S base u.mem R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨on, -, -, plain⟩ := flagMasks flags
  have free := pushFlag flags
  rw [← spend.flagsArg] at on plain free
  rw [p2sh, ite_eq_left rfl] at on
  refine enterEval services.sha services.guards fixed entry free fun c pcC linkC regsC args h => ?_
  rw [scriptRequests, ← Nat.add_assoc] at h
  refine runScript services fixed spend h pcC (mainRegs regsC).1 linkC args (by decide)
    (.inl rfl) (h.input fixed.sig (.inl rfl)) runs (by simp) plain
    (by rw [cells_slots]; decide) (by rw [cells_slots]; decide)
    fun v new cap1 rows1 back value status items _ h2 => ?_
  have regsV := backRegs regsC back mainOwn
  generalize ran : Script.eval flags .base (ctx.signatureChecker Option.none Option.none) 0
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
    refine .code path (verifyExitFirst fixed (same.symm ▸ (h2.fewer (j :=
      need + lock + (n + 1)))) ⟨pcW, ?_⟩ (same ▸ status) next)
    exact joinRegs (headRegs (headRegs (headRegs regsW))) (List.forall_mem_singleton.mpr zero)
  | ok stack =>
    obtain rfl := items stack rfl
    obtain ⟨short, runs'⟩ := bound _ ran
    rw [stackItems_length] at short
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le short
    have h3 : VerifyStage H S base u.mem R mine (k + need + lock + rows1.length + 1)
        v.mem R.cells new cap1 rows1 0 0 [] [] := by
      refine VerifyStage.fewer (j := j) ?_
      convert h2 using 1
      omega
    refine copyStack fixed h3 startAbove (by rw [cells_slots]; decide) on ⟨back.pc, regsV⟩ value
      fun w new' cap' copies site copied h => ?_
    refine runSecond services fixed spend runs' ran (h.forget fun v mem => by
      simp only [mainCells, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at mem ⊢
      tauto) site copied (by omega) (fun x out cap rows done => reached x out cap rows new' cap'
        copies ?_ done) next
    have count := congrArg List.length copied
    simp only [List.length_map] at count
    omega

end BtcLean.Impl.ISA.RV64.CoreScriptHash
