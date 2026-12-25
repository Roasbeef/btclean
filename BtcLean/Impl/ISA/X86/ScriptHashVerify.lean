import BtcLean.Impl.ISA.X86.ScriptHashEnter
import BtcLean.Impl.ISA.X86.ScriptHashLock

/-!
  # VerifyScript for script hash outputs on x86-64

  Checked claims:
  * From its entry to its return VerifyScript has the verdict and the status
    of the reference rule, for every simple unlocking script and every
    simple redeem script.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (SimpleScript payToScriptHashScript eval_simple_length)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Script (SpendContext verifyScript)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {fs table tx cache : Word} {R : VerifyCall} {mine : List (Word × Nat)} {k n tokens : Nat}
  {u : State} {post : State → Prop} {ctx : SpendContext} {flags : Script.Flags}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {hash : List UInt8}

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

/-- The storage requests that suffice for an unlocking script of `n` tokens
and a redeem script of `tokens` tokens. -/
def verifyRequests (n tokens : Nat) : Nat := 23 * tokens + 1 + 23 * 3 + (n + 1) + 23 * n

/-- VerifyScript has the result of the reference rule. -/
theorem verifyScriptHash (services : Services p H lib S base encode pair)
    (cover : lib.Covers (pushLibrary p)) (fixed : VerifyFixed p H lib S base u.mem fs R)
    (spend : VerifySpend p H S base R table tx cache ctx flags) (p2sh : flags.p2sh = true)
    (entry : VerifyEntry p H S base fs R mine (k + verifyRequests n tokens) u)
    (lock : R.lockCode = payToScriptHashScript hash) (size : hash.length = 20)
    (simple : SimpleScript n R.sigCode) (few : n ≤ 1000)
    (redeem : Redeemable flags ctx R.sigCode R.lockCode tokens)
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
  rw [verifyRequests, ← Nat.add_assoc] at h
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
      23 * tokens + 1 + 23 * 3 + (n + 1))).forget fun v mem => by
        simp [startCells, VerifyCall.cells, mem]) ⟨pcW, tlsW, path.direction.trans dfV, w4,
      w5.trans (v5.trans c5), w15.trans (v15.trans c15)⟩ rfl (same ▸ status)
        fun v done => next v { done with value := done.value.trans w12 })
  | ok stack =>
    obtain rfl := items stack rfl
    have short := eval_simple_length simple (by simpa using by omega) first
    rw [stackItems_length, List.length_nil, Nat.zero_add] at short
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le short
    have h3 : VerifyStage H S base u.mem R mine (k + 23 * tokens + 1 + 23 * 3 + rows1.length + 1)
        v.mem (startCells R) new cap1 rows1 0 0 [] [] := by
      refine VerifyStage.fewer (j := j) ?_
      convert h2 using 1
      omega
    refine copyStack fixed h3 startAbove (by rw [startSlots]; decide)
      (by simp [startCells, VerifyCall.cells]) on pcV tlsV dfV v4 (v5.trans c5) (v15.trans c15)
      (value.trans (by simp [verdictWord])) fun w new' cap' copies site copied h => ?_
    exact runLock services cover fixed spend p2sh lock size first redeem (h.forget fun v mem => by
      simp only [mainCells, startCells, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at mem ⊢
      tauto) site copied (by omega) next

end BtcLean.Impl.ISA.X86.ScriptHash
