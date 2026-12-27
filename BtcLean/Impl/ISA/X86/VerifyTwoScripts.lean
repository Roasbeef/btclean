import BtcLean.Impl.ISA.X86.ScriptHashEnter
import BtcLean.Impl.ISA.X86.ScriptHashLock

/-!
  # The first two scripts in VerifyScript on x86-64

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

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (SimpleScript eval_simple_length)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Script (CheckContext verifyScriptBy)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs out out' table tx cache : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k n l need cost first cap cap' : Nat} {rows rows' : List StackRow}
  {u : State} {post : State → Prop} {ctx : CheckContext} {flags : Script.Flags}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The slots of the variables of the first call. -/
private theorem startSlots : cellSlots (startCells R) = mainSlots.tail := by
  change (56#64, 8) :: cellSlots R.cells = _
  rw [cells_slots]
  rfl

/-- They lie above the scratch space of the storage functions. -/
private theorem startAbove : Above (startCells R) := by
  intro z mem
  rw [startSlots] at mem
  revert z
  decide

/-- The flag for push-only scripts is off. -/
private theorem pushFlag (flags : Script.Flags) :
    Eval.Consensus.argument flags &&& 32#64 = 0 := by
  cases flags
  decide +revert +kernel

/-- The second script has left a true top element. The function goes on with
the test for a witness program. -/
structure TopReached (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (fs : Word) (R : VerifyCall) (flags : Script.Flags) (ctx : CheckContext)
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
  site : RunSite fs R (verifyEntry + 950) v
  /-- The start of the first stack. -/
  out_ : v.regs 13 = out
  /-- Its end. -/
  stop : v.regs 3 = out + word (24 * rows.length)

/-- The storage requests for an unlocking script that needs `first` of them
and leaves at most `n` elements, a locking script that needs `lock` and
`need` requests after both. -/
def runRequests (need lock n first : Nat) : Nat := need + lock + (n + 1) + first

/-- The same for an unlocking script of `n` tokens and a locking script of
`l` tokens, both of the single-key templates. -/
def scriptRequests (need l n : Nat) : Nat := runRequests need (23 * l) n (23 * n)

/-- The run of the unlocking script. The state after it does not depend on
the flags. -/
theorem runFirst (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R)
    (spend : VerifySpend p H lib S base R table tx cache ctx flags)
    (entry : VerifyEntry p H S base fs R mine (k + need + first) u)
    (runs : Runnable (Throws p H lib S base) .base flags ctx first R.sigCode [])
    (passed : ∀ v out cap rows, Script.eval flags .base
      (ctx.spendChecker.signatureChecker none none) 0
        R.sigCode [] = .ok (stackItems rows) →
      v.pc = verifyEntry + 324 → v.fsBase = fs → v.directionFlag = false →
      v.regs 4 = R.sp + 18446744073709551600#64 → v.regs 5 = R.sp + 752#64 →
      v.regs 15 = R.err → (v.regs 0).truncate 8 = 1#8 →
      VerifyStage H S base u.mem R mine (k + need) v.mem (startCells R) out cap rows 0 0 [] [] →
      Served p lib post v)
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (spendValue (verifyScriptBy flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScriptBy flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨-, -, -, plain⟩ := flagMasks flags
  have free := pushFlag flags
  rw [← spend.flagsArg] at plain free
  refine enterCall fixed entry free fun c pcC c4 tlsC dfC c5 c15 args pushed h => ?_
  refine runScript services fixed spend h pcC c4 tlsC dfC args pushed (by decide) (.inl rfl)
    (h.input fixed.sig (.inl rfl)) runs (by simp) plain
    (by rw [startSlots]; decide) (by rw [startSlots]; decide)
    fun v new cap1 rows1 back value status items _ h2 => ?_
  obtain ⟨pcV, v4, keptV, tlsV, dfV⟩ := back
  rw [calleeSaved_all] at keptV
  obtain ⟨-, v5, -, -, -, v15⟩ := keptV
  generalize ran : Script.eval flags .base (ctx.spendChecker.signatureChecker Option.none
    Option.none) 0
    R.sigCode (stackItems []) = result at *
  change Script.eval _ _ _ _ _ [] = _ at ran
  cases result with
  | error e =>
    rw [verify_firstError ran] at next
    have linked := fixed.linked.work fixed.ses h2.work
    obtain ⟨pcU, g, f, m, fsU⟩ := v
    dsimp only at *
    subst pcV tlsV
    obtain ⟨-, w, path, pcW, tlsW, w4, w5, w15, w12, same⟩ := firstFailed (f := f) (r := g)
      (fs := fsU) linked room v4
      (value.trans (by simp [verdictWord]))
    exact .code path (verifyExitFirst fixed (same.symm ▸ (h2.fewer (j := need)).forget
      fun v mem => by simp [startCells, VerifyCall.cells, mem]) ⟨pcW, tlsW,
      path.direction.trans dfV, w4, w5.trans (v5.trans c5), w15.trans (v15.trans c15)⟩ rfl
        (same ▸ status) fun v done => next v { done with value := done.value.trans w12 })
  | ok stack =>
    obtain rfl := items stack rfl
    exact passed v new cap1 rows1 ran pcV tlsV dfV v4 (v5.trans c5) (v15.trans c15)
      (value.trans (by simp [verdictWord])) h2

/-- From the entry to the test for a witness program, if the function keeps a
copy of the stack. -/
theorem runBoth (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R)
    (spend : VerifySpend p H lib S base R table tx cache ctx flags) (p2sh : flags.p2sh = true)
    (entry : VerifyEntry p H S base fs R mine (k + runRequests need cost n first) u)
    (runs : Runnable (Throws p H lib S base) .base flags ctx first R.sigCode [])
    (bound : ∀ stack, Script.eval flags .base (ctx.spendChecker.signatureChecker none none) 0
      R.sigCode [] =
      .ok stack → stack.length ≤ n) (few : n ≤ 1000)
    (locks : ∀ stack, Script.eval flags .base (ctx.spendChecker.signatureChecker none none) 0
      R.sigCode [] =
      .ok stack → Runnable (Throws p H lib S base) .base flags ctx cost R.lockCode stack)
    (reached : ∀ v out cap rows out' cap' rows', rows'.length ≤ n →
      TopReached p H S base u.mem fs R flags ctx mine (k + need) out cap rows out' cap' rows' v →
      Served p lib post v)
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (spendValue (verifyScriptBy flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScriptBy flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨on, -⟩ := flagMasks flags
  rw [← spend.flagsArg, p2sh, ite_eq_left rfl] at on
  rw [runRequests, ← Nat.add_assoc] at entry
  refine runFirst services fixed spend entry runs
    (fun v new cap1 rows1 ran pc tls df r4 r5 r15 value h => ?_) next
  have short := bound _ ran
  rw [stackItems_length] at short
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le short
  have h3 : VerifyStage H S base u.mem R mine (k + need + cost + rows1.length + 1)
      v.mem (startCells R) new cap1 rows1 0 0 [] [] := by
    refine VerifyStage.fewer (j := j) ?_
    convert h using 1
    omega
  refine copyStack fixed h3 (by omega) startAbove (by rw [startSlots]; decide)
    (by simp [startCells, VerifyCall.cells]) on pc tls df r4 r5 r15 value
    fun w new' cap' copies site copied h => ?_
  have equal : stackItems copies = stackItems rows1 := congrArg List.reverse copied
  refine runLock services fixed spend mainSlots_eq (fun _ => List.mem_cons_of_mem _)
    (locks _ ran) ran (h.forget fun v mem => by
      simp only [mainCells, startCells, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at mem ⊢
      tauto) site (by omega) (fun x out cap rows second top stage site r13 r3 =>
        reached x out cap rows new' cap' copies ?_
          ⟨equal ▸ ran, equal ▸ second, top, stage, site, r13, r3⟩) next
  have count := congrArg List.length copied
  simp only [List.length_map] at count
  omega

/-- The same for two scripts of the single-key templates. -/
theorem runBothSimple (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R)
    (spend : VerifySpend p H lib S base R table tx cache ctx flags) (p2sh : flags.p2sh = true)
    (entry : VerifyEntry p H S base fs R mine (k + scriptRequests need l n) u)
    (simple : SimpleScript n R.sigCode) (few : n ≤ 1000) (lock : SimpleScript l R.lockCode)
    (reached : ∀ v out cap rows out' cap' rows', rows'.length ≤ n →
      TopReached p H S base u.mem fs R flags ctx mine (k + need) out cap rows out' cap' rows' v →
      Served p lib post v)
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (spendValue (verifyScriptBy flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScriptBy flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u :=
  runBoth services fixed spend p2sh entry (runnable_simple simple)
    (fun _ done => by simpa using eval_simple_length simple (by simpa using few) done) few
    (fun _ _ => runnable_simple lock) reached next

end BtcLean.Impl.ISA.X86.ScriptHash
