import BtcLean.Impl.ISA.RV64.CoreScriptHashRedeem
import BtcLean.Impl.ISA.RV64.CoreScriptHashTopState
import BtcLean.Impl.ISA.X86.ScriptHashRules

/-!
  # The run of the locking script on RV64

  Checked claims:
  * If the locking script fails or leaves a false top element, the function
    returns with the verdict and the status of the reference rule.
  * Otherwise it goes on with the test for a witness program.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (SimpleScript payToScriptHashScript)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus topTrue flagMasks
  verify_secondError verify_topFalse)
open CoreSpend hiding Linked
open CoreEval
open BtcLean.Script (CheckContext verifyScriptBy)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {out out' table tx cache obj data ret x : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k cap cap' need cost : Nat} {rows rows' : List StackRow}
  {vals : List (Word × Nat × Word)} {u : State} {post : State → Prop} {ctx : CheckContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {hash code : List UInt8}

/-- A script of the caller is an input of each call. -/
theorem VerifyStage.input
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    {limit : Nat} (script : ScriptInput p H start R.ranges obj data code limit)
    (place : x = 216#64 ∨ x = 344#64 ∨ x = 472#64) {g : Nat → Word}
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
theorem prepareLock (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base start R) (slots : cellSlots vals = cellSlots (mainCells R))
    (h : VerifyStage H S base start R mine k u.mem vals out cap rows out' cap' rows' temp)
    (site : VerifySite R.main (verifyEntry + 254) u)
    (next : ∀ v, Regs R.main v.regs → v.pc = evalEntry → v.regs 1 = verifyEntry + 328 →
      Regs (callRegs R R.lock (R.sp + 344#64)) v.regs →
      VerifyStage H S base start R mine k v.mem vals out cap rows out' cap' rows' temp →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  have step {os : List (Word × Nat)} {m heap : Memory}
      (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
      (keep : Changes (spots R.sp os) m heap)
      (gap : ∀ o ∈ os, ∀ z ∈ vectorSlots, SlotsApart o z)
      (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216)
      (away : ∀ o ∈ os, ∀ z ∈ cellSlots vals, SlotsApart o z) :
      VerifyStage H S base start R mine k heap vals out cap rows out' cap' rows' temp :=
    h.changes fixed keep gap fit (h.cells.changes keep (spots_apart away))
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 254 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨a, path, regsA, pcA, linkA, dstA, countA, keepA⟩ := lockFirst
    (fixed.linked.work fixed.ses h.work) room hold
  have h1 := step h keepA (by decide) (by decide) (by rw [slots, main_slots]; decide)
  refine .code path (clearSlot services.sha fixed h1.work ⟨pcA, rfl, linkA, (mainRegs regsA).1,
    fun _ _ => rfl⟩ (by decide) dstA countA (by decide) fun v back keepV => ?_)
  have h2 := step h1 keepV (by decide) (by decide) (by rw [slots, main_slots]; decide)
  have regsV := backRegs regsA back mainOwn
  obtain ⟨pcU, g, m1⟩ := v
  obtain rfl : pcU = verifyEntry + 276 := back.pc
  dsimp only at *
  obtain ⟨b, path, regsB, pcB, linkB, dstB, countB, keepB⟩ := lockSecond
    (fixed.linked.work fixed.ses h2.work) room regsV
  have h3 := step h2 keepB (by decide) (by decide) (by rw [slots, main_slots]; decide)
  refine .code path (clearSlot services.sha fixed h3.work ⟨pcB, rfl, linkB, (mainRegs regsB).1,
    fun _ _ => rfl⟩ (by decide) dstB countB (by decide) fun v back keepV => ?_)
  have h4 := step h3 keepV (by decide) (by decide) (by rw [slots, main_slots]; decide)
  have regsV := backRegs regsB back mainOwn
  obtain ⟨pcU, g, m1⟩ := v
  obtain rfl : pcU = verifyEntry + 302 := back.pc
  dsimp only at *
  obtain ⟨c, path, regsC, pcC, linkC, args, keepC⟩ := lockCall
    (fixed.linked.work fixed.ses h4.work) room regsV
  exact .code path (next c regsC pcC linkC args
    (step h4 keepC (by decide) (by decide) (by rw [slots, main_slots]; decide)))

/-- From the second call to the test for a witness program. -/
theorem runLock (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base start R)
    (spend : VerifySpend p H lib S base R table tx cache ctx flags)
    (slots : cellSlots vals = cellSlots (mainCells R)) (sub : ∀ v ∈ R.cells, v ∈ vals)
    (runs : Runnable (Throws p H lib S base) .base flags ctx cost R.lockCode (stackItems rows))
    (first : Script.eval flags .base (ctx.spendChecker.signatureChecker none none) 0 R.sigCode [] =
      .ok (stackItems rows))
    (h : VerifyStage H S base start R mine (k + need + cost) u.mem vals out cap rows
      out' cap' rows' [])
    (site : VerifySite R.main (verifyEntry + 254) u) (few : rows.length ≤ 1000)
    (reached : ∀ v out cap rows1, Script.eval flags .base
      (ctx.spendChecker.signatureChecker none none) 0
        R.lockCode (stackItems rows) = .ok (stackItems rows1) →
      topTrue (stackItems rows1) = true →
      VerifyStage H S base start R mine (k + need) v.mem vals out cap rows1 out' cap' rows' [] →
      VerifySite R.tested (verifyEntry + 646) v → Served p lib post v)
    (next : ∀ v, VerifyDone p H S base start R mine k
        (spendValue (verifyScriptBy flags ctx R.sigCode R.lockCode R.items))
        (spendStatus (verifyScriptBy flags ctx R.sigCode R.lockCode R.items)) v →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  obtain ⟨-, -, -, plain⟩ := flagMasks flags
  rw [← spend.flagsArg] at plain
  refine prepareLock services fixed slots h site fun c regsC pcC linkC args h1 => ?_
  refine runScript services fixed spend h1 pcC (mainRegs regsC).1 linkC args (by decide)
    (.inr (.inl rfl)) (h1.input fixed.lock (.inr (.inl rfl))) runs few
    plain (by rw [slots, main_slots]; decide) (by rw [slots, main_slots]; decide)
    fun v new cap1 rows1 back value status items _ h2 => ?_
  have regsV := backRegs regsC back mainOwn
  obtain ⟨pcU, g, m1⟩ := v
  obtain rfl : pcU = verifyEntry + 328 := back.pc
  dsimp only at *
  have linked := fixed.linked.work fixed.ses h2.work
  generalize second : Script.eval flags .base (ctx.spendChecker.signatureChecker Option.none
    Option.none) 0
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
      exact reached t new cap1 rows1 rfl top h2 ⟨pcT, regsT⟩
    · rw [ite_eq_right (mt truth.mpr top)] at pcT
      rw [verify_topFalse first second (by simpa using top)] at next
      exact leaveFalse fixed (h2.fewer (j := need)) sub (fun z mem => mainAbove z (slots ▸ mem))
        ⟨pcT, regsT⟩ next

end BtcLean.Impl.ISA.RV64.CoreScriptHash
