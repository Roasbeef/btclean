import BtcLean.Impl.ISA.RV64.CoreScriptHashRedeem
import BtcLean.Impl.ISA.RV64.CoreScriptHashTopState
import BtcLean.Impl.ISA.X86.ScriptHashRules

/-!
  # The run of the locking script on RV64

  Checked claims:
  * From the second EvalScript call to the return the verdict and the status
    are the reference ones for the whole spend.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (SimpleScript payToScriptHashScript)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus topTrue flagMasks Redeemable
  verify_secondError verify_topFalse verify_hash legacyStacks_top scriptHash_empty)
open CoreSpend hiding Linked
open CoreEval
open BtcLean.Script (SpendContext verifyScript)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {out out' table tx cache obj data ret x : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k cap cap' tokens : Nat} {rows rows' : List StackRow}
  {vals : List (Word × Nat × Word)} {u : State} {post : State → Prop} {ctx : SpendContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {hash code : List UInt8}

/-- A script of the caller is an input of each call. -/
theorem VerifyStage.input
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (script : ScriptInput p H start R.ranges obj data code)
    (place : x = 216#64 ∨ x = 344#64 ∨ x = 472#64) {g : Nat → Word} :
    ScriptInput p H m (R.eval g ret (stackBlocks out cap rows) obj data code x).ranges obj data
      code := by
  obtain ⟨names, trail, own⟩ := h.trail
  refine script.later trail fun q mem => ?_
  rw [eval_ranges] at mem
  simp only [List.mem_cons] at mem
  have frame : ∃ r ∈ R.ranges ++ names, Part R.range r := ⟨_, by simp [VerifyCall.ranges], .refl⟩
  obtain ⟨r, own', part⟩ := frame
  rcases mem with rfl | rfl | rfl | rfl | mem
  · exact ⟨r, own', (R.slot 18446744073709484096#64 67520 (by decide)).trans part⟩
  · exact ⟨r, own', (R.slot 56#64 24 (by decide)).trans part⟩
  · exact ⟨(R.err, 4), by simp [VerifyCall.ranges], .refl⟩
  · exact ⟨r, own', (R.slot x 40 (by rcases place with rfl | rfl | rfl <;> decide)).trans part⟩
  · exact ⟨q, List.mem_append_right _ (own q (List.mem_append_left _ mem)), .refl⟩

/-- The slots of the main variables. -/
theorem main_slots : cellSlots (mainCells R) = [((8#64 : Word), 8), (600#64, 8), (616#64, 8),
    (624#64, 8), (632#64, 8), (640#64, 8), (648#64, 8), (656#64, 8), (664#64, 8), (672#64, 8),
    (680#64, 8), (688#64, 8), (696#64, 8), (704#64, 8), (712#64, 8)] := rfl

/-- The execution data of the second call is prepared. -/
private theorem prepare (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (mainCells R) out cap rows out' cap' rows' temp)
    (site : VerifySite R.main (verifyEntry + 254) u)
    (next : ∀ v, Regs R.main v.regs → v.pc = evalEntry → v.regs 1 = verifyEntry + 328 →
      Regs (callRegs R R.lock (R.sp + 344#64)) v.regs →
      VerifyStage H S base start R mine k v.mem (mainCells R) out cap rows out' cap' rows' temp →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  have slots {os : List (Word × Nat)} {m heap : Memory}
      (h : VerifyStage H S base start R mine k m (mainCells R) out cap rows out' cap' rows' temp)
      (keep : Changes (spots R.sp os) m heap)
      (gap : ∀ o ∈ os, ∀ z ∈ vectorSlots, SlotsApart o z)
      (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216)
      (away : ∀ o ∈ os, ∀ z ∈ cellSlots (mainCells R), SlotsApart o z) :
      VerifyStage H S base start R mine k heap (mainCells R) out cap rows out' cap' rows' temp :=
    h.changes fixed keep gap fit (h.cells.changes keep (spots_apart away))
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 254 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨a, path, regsA, pcA, linkA, dstA, countA, keepA⟩ := lockFirst
    (fixed.linked.work fixed.ses h.work) room hold
  have h1 := slots h keepA (by decide) (by decide) (by rw [main_slots]; decide)
  refine .code path (clearSlot services.sha fixed h1.work ⟨pcA, rfl, linkA, (mainRegs regsA).1,
    fun _ _ => rfl⟩ (by decide) dstA countA (by decide) fun v back keepV => ?_)
  have h2 := slots h1 keepV (by decide) (by decide) (by rw [main_slots]; decide)
  have regsV := backRegs regsA back mainOwn
  obtain ⟨pcU, g, m1⟩ := v
  obtain rfl : pcU = verifyEntry + 276 := back.pc
  dsimp only at *
  obtain ⟨b, path, regsB, pcB, linkB, dstB, countB, keepB⟩ := lockSecond
    (fixed.linked.work fixed.ses h2.work) room regsV
  have h3 := slots h2 keepB (by decide) (by decide) (by rw [main_slots]; decide)
  refine .code path (clearSlot services.sha fixed h3.work ⟨pcB, rfl, linkB, (mainRegs regsB).1,
    fun _ _ => rfl⟩ (by decide) dstB countB (by decide) fun v back keepV => ?_)
  have h4 := slots h3 keepV (by decide) (by decide) (by rw [main_slots]; decide)
  have regsV := backRegs regsB back mainOwn
  obtain ⟨pcU, g, m1⟩ := v
  obtain rfl : pcU = verifyEntry + 302 := back.pc
  dsimp only at *
  obtain ⟨c, path, regsC, pcC, linkC, args, keepC⟩ := lockCall
    (fixed.linked.work fixed.ses h4.work) room regsV
  exact .code path (next c regsC pcC linkC args
    (slots h4 keepC (by decide) (by decide) (by rw [main_slots]; decide)))

/-- From the second call to the return. -/
theorem runLock (agrees : EvalAgrees) (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base start R)
    (spend : VerifySpend p H S base R table tx cache ctx flags) (p2sh : flags.p2sh = true)
    (lock : R.lockCode = payToScriptHashScript hash) (size : hash.length = 20)
    (first : Script.eval flags .base (ctx.signatureChecker none none) 0 R.sigCode [] =
      .ok (stackItems rows)) (redeem : Redeemable flags ctx R.sigCode R.lockCode tokens)
    (h : VerifyStage H S base start R mine (k + 23 * tokens + 1 + 23 * 3) u.mem (mainCells R) out
      cap rows out' cap' rows' [])
    (site : VerifySite R.main (verifyEntry + 254) u)
    (copied : rows'.map StackRow.bytes = rows.map StackRow.bytes)
    (few : rows.length ≤ 1000)
    (next : ∀ v, VerifyDone p H S base start R mine k
        (spendValue (verifyScript flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScript flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  obtain ⟨-, -, -, plain⟩ := flagMasks flags
  rw [← spend.flagsArg] at plain
  have simple : SimpleScript 3 R.lockCode := lock ▸ Spend.scriptHashScript_simple size
  have bare : Script.witnessProgram? R.lockCode = none :=
    lock ▸ Script.witnessProgram?_scriptHashScript hash
  have yes : Script.isPayToScriptHash R.lockCode = true :=
    lock ▸ Script.isPayToScriptHash_scriptHashScript size
  have sub : ∀ v ∈ R.cells, v ∈ mainCells R := fun v mem => List.mem_cons_of_mem _ mem
  refine prepare services fixed h site fun c regsC pcC linkC args h1 => ?_
  refine runScript agrees services fixed spend h1 pcC (mainRegs regsC).1 linkC args (by decide)
    (.inr (.inl rfl)) (h1.input fixed.lock (.inr (.inl rfl))) simple few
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
    exact leaveFailed (u := ⟨verifyEntry + 328, g, m1⟩) fixed (h2.fewer (j := 23 * tokens + 1)) sub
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
      have equal : stackItems rows' = stackItems rows := congrArg List.reverse copied
      rcases List.eq_nil_or_concat rows' with rfl | ⟨init, row, rfl⟩
      · rw [← equal, lock] at second
        exact absurd second (scriptHash_empty size _)
      rw [List.concat_eq_append] at h2 copied equal
      rw [stackItems, List.map_append, List.reverse_append] at equal
      change row.bytes :: stackItems init = _ at equal
      have count := congrArg List.length copied
      simp only [List.length_map, List.length_append, List.length_singleton] at count
      obtain ⟨simple', plain'⟩ := redeem row.bytes (stackItems init) (by
        rw [legacyStacks_top first second, ite_eq_left top, equal])
      rw [verify_hash p2sh bare yes (first.trans (congrArg _ equal.symm)) (equal ▸ second) top
        plain'] at next
      refine afterProgram fixed h2 ⟨pcT, regsT⟩ bare fun v site h => ?_
      refine afterHash fixed h site yes fun v site h => ?_
      exact runHash agrees services fixed spend h site simple' (by omega) plain' next
    · rw [ite_eq_right (mt truth.mpr top)] at pcT
      rw [verify_topFalse first second (by simpa using top)] at next
      exact leaveFalse fixed (h2.fewer (j := 23 * tokens + 1)) sub mainAbove ⟨pcT, regsT⟩ next

end BtcLean.Impl.ISA.RV64.CoreScriptHash
