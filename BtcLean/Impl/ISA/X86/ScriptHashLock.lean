import BtcLean.Impl.ISA.X86.ScriptHashHash
import BtcLean.Impl.ISA.X86.ScriptHashLockCode
import BtcLean.Impl.ISA.X86.ScriptHashRules
import BtcLean.Impl.ISA.X86.ScriptHashRun
import BtcLean.Impl.ISA.X86.ScriptHashTopCode
import BtcLean.Impl.ISA.X86.ScriptHashTopState

/-!
  # The run of the locking script on x86-64

  Checked claims:
  * If the locking script fails or leaves a false top element, the function
    returns with the verdict and the status of the reference rule.
  * Otherwise it reaches the test for a witness program. The stack of the
    unlocking script or its copy is unchanged.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Script (CheckContext verifyScriptBy)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs out out' table tx cache obj data ret x : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k cap cap' need cost : Nat} {rows rows' : List StackRow}
  {vals : List (Word × Nat × Word)} {u : State} {post : State → Prop} {ctx : CheckContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {code : List UInt8}

/-- A script of the caller is an input of each call. -/
theorem VerifyStage.input
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    {limit : Nat} (script : ScriptInput p H start R.ranges obj data code limit)
    (place : x = 304#64 ∨ x = 432#64 ∨ x = 560#64) {g : Nat → Word}
    (bound : limit < 2 ^ 64 := by decide) :
    ScriptInput p H m (R.eval g ret (stackBlocks out cap rows) obj data code x).ranges obj data
      code limit := by
  obtain ⟨names, trail, own⟩ := h.trail
  refine script.later trail (fun q mem => ?_) bound
  rw [eval_ranges] at mem
  simp only [List.mem_cons] at mem
  have frame : ∃ r ∈ R.ranges ++ names, Part R.range r := ⟨_, by simp [VerifyCall.ranges], .refl⟩
  obtain ⟨r, own', part⟩ := frame
  rcases mem with rfl | rfl | rfl | rfl | mem
  · exact ⟨r, own', (R.slot 18446744073709483984#64 67616 (by decide)).trans part⟩
  · exact ⟨r, own', (R.slot 112#64 24 (by decide)).trans part⟩
  · exact ⟨(R.err, 4), by simp [VerifyCall.ranges], .refl⟩
  · exact ⟨r, own', (R.slot x 40 (by rcases place with rfl | rfl | rfl <;> decide)).trans part⟩
  · exact ⟨q, List.mem_append_right _ (own q (List.mem_append_left _ mem)), .refl⟩

/-- The slots of the main variables. -/
def mainSlots : List (Word × Nat) := [(24#64, 4), (56#64, 8), (696#64, 8), (712#64, 8),
  (720#64, 8), (728#64, 8), (736#64, 8), (744#64, 8), (752#64, 8), (760#64, 8), (48#64, 8),
  (64#64, 8), (72#64, 8), (80#64, 8), (88#64, 4)]

/-- They are the slots of the main variables. -/
theorem mainSlots_eq : cellSlots (mainCells R) = mainSlots := by
  change (24#64, 4) :: (56#64, 8) :: cellSlots R.cells = _
  rw [cells_slots]
  rfl

/-- From the second call to the test for a witness program. -/
theorem runLock (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base start fs R)
    (spend : VerifySpend p H lib S base R table tx cache ctx flags)
    (slots : cellSlots vals = mainSlots) (own : ∀ v ∈ (56#64, 8, R.lock) :: R.cells, v ∈ vals)
    (runs : Runnable (Throws p H lib S base) .base flags ctx cost R.lockCode (stackItems rows))
    (first : Script.eval flags .base (ctx.spendChecker.signatureChecker none none) 0 R.sigCode [] =
      .ok (stackItems rows))
    (h : VerifyStage H S base start R mine (k + need + cost) u.mem vals out cap rows out' cap'
      rows' [])
    (site : VerifySite fs R (verifyEntry + 408) u)
    (few : rows.length ≤ 1000)
    (reached : ∀ v out cap rows1, Script.eval flags .base
      (ctx.spendChecker.signatureChecker none none) 0
        R.lockCode (stackItems rows) = .ok (stackItems rows1) →
      topTrue (stackItems rows1) = true →
      VerifyStage H S base start R mine (k + need) v.mem vals out cap rows1 out' cap' rows' [] →
      RunSite fs R (verifyEntry + 950) v → v.regs 13 = out →
      v.regs 3 = out + word (24 * rows1.length) → Served p lib post v)
    (next : ∀ v, VerifyDone p H S base start fs R mine k
        (spendValue (verifyScriptBy flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScriptBy flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  have exits : ∀ v ∈ R.exits, v ∈ vals := fun v mem => own v (by simp [VerifyCall.cells, mem])
  obtain ⟨-, -, -, plain⟩ := flagMasks flags
  rw [← spend.flagsArg] at plain
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, r4, r5, r15⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, c, path, pcC, tlsC, c4, c5, c15, args, keep, pushed⟩ := lockCall (lock := R.lock)
    (checker := R.checker) (flags := R.flags) (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) room r4 r5 r15 (fun v mem => h.cells v (own v (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> simp [VerifyCall.cells])))
  have h1 := h.changes fixed keep (by decide) (by decide) (h.cells.changes keep
    (spots_apart (by rw [slots]; decide)))
  refine .code path (runScript services fixed spend h1 pcC c4 tlsC (path.direction.trans df) args
    pushed (by decide) (.inr (.inl rfl)) (h1.input fixed.lock (.inr (.inl rfl))) runs few
    plain (by rw [slots]; decide) (by rw [slots]; decide)
    fun v new cap1 rows1 back value status items _ h2 => ?_)
  obtain ⟨pcV, v4, keptV, tlsV, dfV⟩ := back
  rw [calleeSaved_all] at keptV
  obtain ⟨-, v5, -, -, -, v15⟩ := keptV
  obtain ⟨pcU, g, f', m', fs'⟩ := v
  dsimp only at *
  subst pcV tlsV
  obtain ⟨b0, b1, -⟩ := h2.stackBounds
  have linked := fixed.linked.work fixed.ses h2.work
  generalize second : Script.eval flags .base (ctx.spendChecker.signatureChecker Option.none
    Option.none) 0
    R.lockCode (stackItems rows) = result at *
  cases result with
  | error e =>
    rw [verify_secondError first second] at next
    obtain ⟨-, w, path2, pcW, tlsW, w4, w5, w15, w3, w13, w12, same⟩ := lockReturn
      (ok := False) (f := f') (r := g) (fs := fs') linked room v4 (v5.trans c5)
      (value.trans (by simp [verdictWord])) b0 b1
    exact .code path2 (leaveFailed fixed (same.symm ▸ (h2.fewer (j := need)).forget exits)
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
      w13 w3 (by omega) (h2.cells (56#64, 8, R.lock) (own _ List.mem_cons_self)) facts
    have reg (j : Nat) (other : j ∉ testRegs) : t.regs j = g' j := regs j other
    have dfT := path3.direction.trans dfW
    refine .code path3 ?_
    by_cases top : topTrue (stackItems rows1) = true
    · rw [ite_eq_left (truth.mp top)] at pcT
      exact reached t new cap1 rows1 rfl top (same.symm ▸ h2)
        ⟨⟨pcT, tlsT, dfT, (reg 4 (by decide)).trans w4, (reg 5 (by decide)).trans w5,
          (reg 15 (by decide)).trans (w15.trans (v15.trans c15))⟩,
          lowByte_eq (reg 12 (by decide)) w12⟩ ((reg 13 (by decide)).trans w13)
        ((reg 3 (by decide)).trans w3)
    · rw [ite_eq_right (mt truth.mpr top)] at pcT
      rw [verify_topFalse first second (by simpa using top)] at next
      exact leaveFalse fixed (same.symm ▸ (h2.fewer (j := need)).forget exits)
        ⟨pcT, tlsT, dfT, (reg 4 (by decide)).trans w4, (reg 5 (by decide)).trans w5,
        (reg 15 (by decide)).trans (w15.trans (v15.trans c15))⟩ ((reg 13 (by decide)).trans w13)
        ((reg 3 (by decide)).trans w3) next

end BtcLean.Impl.ISA.X86.ScriptHash
