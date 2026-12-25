import BtcLean.Impl.ISA.X86.ScriptHashVerify

/-!
  # The first two scripts in VerifyScript on x86-64

  VerifyScript runs the unlocking script on an empty stack and the locking
  script on the result. This file follows both runs for any two simple
  scripts. What comes next depends on the form of the locking script.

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
open BtcLean.Script (SpendContext verifyScript)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs out out' table tx cache : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k n l need cap cap' : Nat} {rows rows' : List StackRow}
  {u : State} {post : State → Prop} {ctx : SpendContext} {flags : Script.Flags}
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

/-- The exits need some of the variables. -/
theorem main_exits : ∀ v ∈ R.exits, v ∈ mainCells R := fun v mem => by
  simp [mainCells, VerifyCall.cells, mem]

/-- The second script has left a true top element. The function goes on with
the test for a witness program. -/
structure TopReached (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (fs : Word) (R : VerifyCall) (flags : Script.Flags) (ctx : SpendContext)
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
  site : RunSite fs R (verifyEntry + 950) v
  /-- The start of the first stack. -/
  out_ : v.regs 13 = out
  /-- Its end. -/
  stop : v.regs 3 = out + word (24 * rows.length)

/-- From the second call to the test for a witness program. -/
theorem runSecond (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base start fs R)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (simple : SimpleScript l R.lockCode)
    (first : Script.eval flags .base (ctx.signatureChecker none none) 0 R.sigCode [] =
      .ok (stackItems rows))
    (h : VerifyStage H S base start R mine (k + need + 23 * l) u.mem (mainCells R) out cap rows
      out' cap' rows' [])
    (site : VerifySite fs R (verifyEntry + 408) u)
    (copied : rows'.map StackRow.bytes = rows.map StackRow.bytes) (few : rows.length ≤ 1000)
    (reached : ∀ v out cap rows, TopReached p H S base start fs R flags ctx mine (k + need) out cap
      rows out' cap' rows' v → Served p lib post v)
    (next : ∀ v, VerifyDone p H S base start fs R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  have equal : stackItems rows' = stackItems rows := congrArg List.reverse copied
  obtain ⟨-, -, -, plain⟩ := flagMasks flags
  rw [← spend.flagsArg] at plain
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, r4, r5, r15⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, c, path, pcC, tlsC, c4, c5, c15, args, keep, pushed⟩ := lockCall (lock := R.lock)
    (checker := R.checker) (flags := R.flags) (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) room r4 r5 r15 (fun v mem => h.cells v (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> simp [mainCells, VerifyCall.cells]))
  have h1 := h.changes fixed keep (by decide) (by decide) (h.cells.changes keep
    (spots_apart (by rw [mainSlots_eq]; decide)))
  refine .code path (runScript services fixed spend h1 pcC c4 tlsC (path.direction.trans df) args
    pushed (by decide) (.inr (.inl rfl)) (h1.input fixed.lock (.inr (.inl rfl))) simple few
    plain (by rw [mainSlots_eq]; decide) (by rw [mainSlots_eq]; decide)
    fun v new cap1 rows1 back value status items _ h2 => ?_)
  obtain ⟨pcV, v4, keptV, tlsV, dfV⟩ := back
  rw [calleeSaved_all] at keptV
  obtain ⟨-, v5, -, -, -, v15⟩ := keptV
  obtain ⟨pcU, g, f', m', fs'⟩ := v
  dsimp only at *
  subst pcV tlsV
  obtain ⟨b0, b1, -⟩ := h2.stackBounds
  have linked := fixed.linked.work fixed.ses h2.work
  generalize second : Script.eval flags .base (ctx.signatureChecker Option.none Option.none) 0
    R.lockCode (stackItems rows) = result at *
  cases result with
  | error e =>
    rw [verify_secondError first second] at next
    obtain ⟨-, w, path2, pcW, tlsW, w4, w5, w15, w3, w13, w12, same⟩ := lockReturn
      (ok := False) (f := f') (r := g) (fs := fs') linked room v4 (v5.trans c5)
      (value.trans (by simp [verdictWord])) b0 b1
    exact .code path2 (leaveFailed fixed (same.symm ▸ (h2.fewer (j := need)).forget main_exits)
      ⟨pcW, tlsW, path2.direction.trans dfV, w4, w5, w15.trans (v15.trans c15)⟩ w13 w3 w12
      (same ▸ status) next)
  | ok stack =>
    obtain rfl := items stack rfl
    obtain ⟨-, w, path2, pcW, tlsW, w4, w5, w15, w3, w13, w12, same⟩ := lockReturn
      (ok := True) (f := f') (r := g) (fs := fs') linked room v4 (v5.trans c5)
      (value.trans (by simp [verdictWord])) b0 b1
    refine .code path2 ?_
    obtain ⟨a, bytes, truth, facts⟩ := h2.top fixed
    have fits := h2.stack.fits
    have small := h2.stack.small
    have dfW := path2.direction.trans dfV
    obtain ⟨pcU, g', f1, m1, fs1⟩ := w
    dsimp only at *
    subst tlsW same
    simp only [↓reduceIte] at pcW w12
    subst pcW
    obtain ⟨-, t, path3, pcT, tlsT, regs, same⟩ := topTest (f := f1) (fs := fs1) linked room w5
      w13 w3 (by omega) (h2.cells (56#64, 8, R.lock) (by simp [mainCells])) facts
    have reg (j : Nat) (other : j ∉ testRegs) : t.regs j = g' j := regs j other
    have dfT := path3.direction.trans dfW
    refine .code path3 ?_
    by_cases top : topTrue (stackItems rows1) = true
    · rw [ite_eq_left (truth.mp top)] at pcT
      exact reached t new cap1 rows1 ⟨equal ▸ first, equal ▸ second, top, same.symm ▸ h2,
        ⟨⟨pcT, tlsT, dfT, (reg 4 (by decide)).trans w4, (reg 5 (by decide)).trans w5,
          (reg 15 (by decide)).trans (w15.trans (v15.trans c15))⟩,
          lowByte_eq (reg 12 (by decide)) w12⟩, (reg 13 (by decide)).trans w13,
        (reg 3 (by decide)).trans w3⟩
    · rw [ite_eq_right (mt truth.mpr top)] at pcT
      rw [verify_topFalse first second (by simpa using top)] at next
      exact leaveFalse fixed (same.symm ▸ (h2.fewer (j := need)).forget main_exits)
        ⟨pcT, tlsT, dfT, (reg 4 (by decide)).trans w4, (reg 5 (by decide)).trans w5,
        (reg 15 (by decide)).trans (w15.trans (v15.trans c15))⟩ ((reg 13 (by decide)).trans w13)
        ((reg 3 (by decide)).trans w3) next

/-- The storage requests for an unlocking script of `n` tokens, a locking
script of `l` tokens and `need` requests after both. -/
def scriptRequests (need l n : Nat) : Nat := need + 23 * l + (n + 1) + 23 * n

/-- From the entry to the test for a witness program. -/
theorem runBoth (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base u.mem fs R)
    (spend : VerifySpend p H S base R table tx cache ctx flags) (p2sh : flags.p2sh = true)
    (entry : VerifyEntry p H S base fs R mine (k + scriptRequests need l n) u)
    (simple : SimpleScript n R.sigCode) (few : n ≤ 1000) (lock : SimpleScript l R.lockCode)
    (reached : ∀ v out cap rows out' cap' rows', rows'.length ≤ n →
      TopReached p H S base u.mem fs R flags ctx mine (k + need) out cap rows out' cap' rows' v →
      Served p lib post v)
    (next : ∀ v, VerifyDone p H S base u.mem fs R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨on, -, -, plain⟩ := flagMasks flags
  have free := pushFlag flags
  rw [← spend.flagsArg] at on plain free
  rw [p2sh, ite_eq_left rfl] at on
  refine enterCall fixed entry free fun c pcC c4 tlsC dfC c5 c15 args pushed h => ?_
  rw [scriptRequests, ← Nat.add_assoc] at h
  refine runScript services fixed spend h pcC c4 tlsC dfC args pushed (by decide) (.inl rfl)
    (h.input fixed.sig (.inl rfl)) simple (by simp) plain
    (by rw [startSlots]; decide) (by rw [startSlots]; decide)
    fun v new cap1 rows1 back value status items _ h2 => ?_
  obtain ⟨pcV, v4, keptV, tlsV, dfV⟩ := back
  rw [calleeSaved_all] at keptV
  obtain ⟨-, v5, -, -, -, v15⟩ := keptV
  generalize first : Script.eval flags .base (ctx.signatureChecker Option.none Option.none) 0
    R.sigCode (stackItems []) = result at *
  change Script.eval _ _ _ _ _ [] = _ at first
  cases result with
  | error e =>
    rw [verify_firstError first] at next
    have linked := fixed.linked.work fixed.ses h2.work
    obtain ⟨pcU, g, f, m, fsU⟩ := v
    dsimp only at *
    subst pcV tlsV
    obtain ⟨-, w, path, pcW, tlsW, w4, w5, w15, w12, same⟩ := firstFailed (f := f) (r := g)
      (fs := fsU) linked room v4
      (value.trans (by simp [verdictWord]))
    exact .code path (verifyExitFirst fixed (same.symm ▸ (h2.fewer (j :=
      need + 23 * l + (n + 1))).forget fun v mem => by
        simp [startCells, VerifyCall.cells, mem]) ⟨pcW, tlsW, path.direction.trans dfV, w4,
      w5.trans (v5.trans c5), w15.trans (v15.trans c15)⟩ rfl (same ▸ status)
        fun v done => next v { done with value := done.value.trans w12 })
  | ok stack =>
    obtain rfl := items stack rfl
    have short := eval_simple_length simple (by simpa using by omega) first
    rw [stackItems_length, List.length_nil, Nat.zero_add] at short
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le short
    have h3 : VerifyStage H S base u.mem R mine (k + need + 23 * l + rows1.length + 1)
        v.mem (startCells R) new cap1 rows1 0 0 [] [] := by
      refine VerifyStage.fewer (j := j) ?_
      convert h2 using 1
      omega
    refine copyStack fixed h3 startAbove (by rw [startSlots]; decide)
      (by simp [startCells, VerifyCall.cells]) on pcV tlsV dfV v4 (v5.trans c5) (v15.trans c15)
      (value.trans (by simp [verdictWord])) fun w new' cap' copies site copied h => ?_
    refine runSecond services fixed spend lock first (h.forget fun v mem => by
      simp only [mainCells, startCells, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at mem ⊢
      tauto) site copied (by omega) (fun x out cap rows done => reached x out cap rows new' cap'
        copies ?_ done) next
    have count := congrArg List.length copied
    simp only [List.length_map] at count
    omega

end BtcLean.Impl.ISA.X86.ScriptHash
