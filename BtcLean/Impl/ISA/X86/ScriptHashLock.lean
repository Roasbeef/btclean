import BtcLean.Impl.ISA.X86.ScriptHashRedeem
import BtcLean.Impl.ISA.X86.ScriptHashLockCode
import BtcLean.Impl.ISA.X86.ScriptHashRules
import BtcLean.Impl.ISA.X86.ScriptHashTopCode

/-!
  # The run of the locking script on x86-64

  Checked claims:
  * From the second EvalScript call to the return the verdict and the status
    are the reference ones for the whole spend.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (SimpleScript payToScriptHashScript)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Script (SpendContext verifyScript)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs out out' table tx cache obj data ret x : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k cap cap' tokens : Nat} {rows rows' : List StackRow}
  {vals : List (Word × Nat × Word)} {u : State} {post : State → Prop} {ctx : SpendContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {hash code : List UInt8}

/-- A script of the caller is an input of each call. -/
theorem VerifyStage.input
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (script : ScriptInput p H start R.ranges obj data code)
    (place : x = 304#64 ∨ x = 432#64 ∨ x = 560#64) {g : Nat → Word} :
    ScriptInput p H m (R.eval g ret (stackBlocks out cap rows) obj data code x).ranges obj data
      code := by
  obtain ⟨names, trail, own⟩ := h.trail
  refine script.later trail fun q mem => ?_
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

/-- From the second call to the return. -/
theorem runLock (services : Services p H lib S base encode pair)
    (cover : lib.Covers (pushLibrary p)) (fixed : VerifyFixed p H lib S base start fs R)
    (spend : VerifySpend p H S base R table tx cache ctx flags) (p2sh : flags.p2sh = true)
    (lock : R.lockCode = payToScriptHashScript hash) (size : hash.length = 20)
    (first : Script.eval flags .base (ctx.signatureChecker none none) 0 R.sigCode [] =
      .ok (stackItems rows)) (redeem : Redeemable flags ctx R.sigCode R.lockCode tokens)
    (h : VerifyStage H S base start R mine (k + 23 * tokens + 1 + 23 * 3) u.mem (mainCells R) out
      cap rows out' cap' rows' [])
    (site : VerifySite fs R (verifyEntry + 408) u)
    (copied : rows'.map StackRow.bytes = rows.map StackRow.bytes)
    (few : rows.length + tokens ≤ 682) (few3 : rows.length + 3 ≤ 682)
    (next : ∀ v, VerifyDone p H S base start fs R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨-, -, -, plain⟩ := flagMasks flags
  rw [← spend.flagsArg] at plain
  have some : R.lockCode ≠ [] := by rw [lock]; simp [payToScriptHashScript]
  have simple : SimpleScript 3 R.lockCode := lock ▸ Spend.scriptHashScript_simple size
  have bare : Script.witnessProgram? R.lockCode = none :=
    lock ▸ Script.witnessProgram?_scriptHashScript hash
  have yes : Script.isPayToScriptHash R.lockCode = true :=
    lock ▸ Script.isPayToScriptHash_scriptHashScript size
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
    pushed (by decide) (.inr (.inl rfl)) (h1.input fixed.lock (.inr (.inl rfl))) some simple few3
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
    exact .code path2 (leaveFailed fixed (same.symm ▸ (h2.fewer (j := 23 * tokens + 1)).forget
      fun v mem => by simp [mainCells, VerifyCall.cells, mem]) ⟨pcW, tlsW,
      path2.direction.trans dfV, w4, w5, w15.trans (v15.trans c15)⟩ w13 w3 w12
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
      have equal : stackItems rows' = stackItems rows := congrArg List.reverse copied
      rcases List.eq_nil_or_concat rows' with rfl | ⟨init, row, rfl⟩
      · rw [← equal, lock] at second
        exact absurd second (scriptHash_empty size _)
      rw [List.concat_eq_append] at h2 copied equal
      rw [stackItems, List.map_append, List.reverse_append] at equal
      change row.bytes :: stackItems init = _ at equal
      have count := congrArg List.length copied
      simp only [List.length_map, List.length_append, List.length_singleton] at count
      obtain ⟨nonempty, simple', plain'⟩ := redeem row.bytes (stackItems init) (by
        rw [legacyStacks_top first second, ite_eq_left top, equal])
      rw [verify_hash p2sh bare yes (first.trans (congrArg _ equal.symm)) (equal ▸ second) top
        plain'] at next
      refine afterProgram fixed (same.symm ▸ h2) ⟨⟨pcT, tlsT, dfT, (reg 4 (by decide)).trans w4,
        (reg 5 (by decide)).trans w5, (reg 15 (by decide)).trans (w15.trans (v15.trans c15))⟩,
        (reg 12 (by decide)).trans w12⟩ bare fun v site h => ?_
      refine afterHash fixed h site yes fun v site h => ?_
      exact runHash services cover fixed spend h site nonempty simple' (by omega) plain' next
    · rw [ite_eq_right (mt truth.mpr top)] at pcT
      rw [verify_topFalse first second (by simpa using top)] at next
      exact leaveFalse fixed (same.symm ▸ (h2.fewer (j := 23 * tokens + 1)).forget
        fun v mem => by simp [mainCells, VerifyCall.cells, mem]) ⟨pcT, tlsT, dfT,
        (reg 4 (by decide)).trans w4, (reg 5 (by decide)).trans w5,
        (reg 15 (by decide)).trans (w15.trans (v15.trans c15))⟩ ((reg 13 (by decide)).trans w13)
        ((reg 3 (by decide)).trans w3) next

end BtcLean.Impl.ISA.X86.ScriptHash
