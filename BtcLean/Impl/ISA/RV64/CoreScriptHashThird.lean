import BtcLean.Impl.ISA.RV64.CoreScriptHashAccepted
import BtcLean.Impl.ISA.RV64.CoreScriptHashRun
import BtcLean.Impl.ISA.RV64.CoreScriptHashTopState

/-!
  # The run of the redeem script on RV64

  Checked claims:
  * From the third EvalScript call to the return the verdict and the status
    are the reference ones for the redeem script and the rest of the stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (SimpleScript)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus topTrue witnessRule redeemRule
  flagMasks)
open CoreSpend hiding Linked
open CoreEval
open BtcLean.Script (SpendContext castToBool)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {out out' table tx cache dst : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k cap cap' tokens : Nat} {rows rows' : List StackRow}
  {u : State} {post : State → Prop} {ctx : SpendContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {code : List UInt8} {vals : List (Word × Nat × Word)}

/-- The ranges of the call miss the object and the bytes of the script. -/
private theorem heldClear
    (h : HeldStage H S base start R mine k m dst code.length out cap rows out' cap' rows'
      (heldBlocks dst code.length))
    (fixed : VerifyFixed p H lib S base start R) (held : HeldScript m R dst code)
    {g : Nat → Word} {ret : Word} {r : Word × Nat}
    (mem : r ∈ (R.eval g ret (stackBlocks out cap rows) (R.sp + 152#64) dst code 472#64).ranges) :
    Apart r (R.sp + 152#64, 32) ∧ Apart r (dst, code.length) := by
  have slot (o : Word × Nat) (fit : (o.1 + 68496#64).toNat + o.2 ≤ 69216)
      (gap : SlotsApart o (152#64, 32)) :
      Apart (R.sp + o.1, o.2) (R.sp + 152#64, 32) ∧
        Apart (R.sp + o.1, o.2) (dst, code.length) :=
    ⟨gap.spots, h.heldAway held.short (fixed.slot o.1 o.2 fit)
      (gap.spots.mono_right (.head (by decide)))⟩
  have inside := fixed.slot 152#64 32 (by decide)
  rw [eval_ranges] at mem
  simp only [List.mem_cons] at mem
  rcases mem with rfl | rfl | rfl | rfl | mem
  · exact slot (18446744073709484096#64, 67520) (by decide) (by decide)
  · exact slot (56#64, 24) (by decide) (by decide)
  · have gap := fixed.errSlots (os := [(152#64, 32)]) (by decide) _ (List.mem_singleton_self _) _
      (List.mem_singleton_self _)
    exact ⟨gap, h.heldAway held.short fixed.errInside (gap.mono_right (.head (by decide)))⟩
  · exact slot (472#64, 40) (by decide) (by decide)
  · exact ⟨(h.away inside r (List.mem_append_left _ mem)).symm,
      h.heldApart fixed held.short (List.mem_append_left _ mem)⟩

/-- The script is an input of the call. -/
private theorem heldInput
    (h : HeldStage H S base start R mine k m dst code.length out cap rows out' cap' rows'
      (heldBlocks dst code.length))
    (fixed : VerifyFixed p H lib S base start R) (held : HeldScript m R dst code)
    {g : Nat → Word} {ret : Word} :
    ScriptInput p H m (R.eval g ret (stackBlocks out cap rows) (R.sp + 152#64) dst code
      472#64).ranges (R.sp + 152#64) dst code :=
  ⟨h.heldAt (fun v mem => List.mem_cons_of_mem _ mem) fixed held,
    h.work.owned (r := (R.sp + 152#64, 32)) ⟨S, List.mem_cons_self,
    fixed.slot 152#64 32 (by decide)⟩, h.work.owned (r := (dst, code.length))
    (heldInside fixed held.short), fun _ mem => (heldClear h fixed held mem).1,
    fun _ mem => (heldClear h fixed held mem).2⟩

/-- The end after the redeem script has run without an error. -/
private theorem afterRun (fixed : VerifyFixed p H lib S base start R)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (h : HeldStage H S base start R mine k u.mem dst code.length out cap rows out' cap' rows'
      (heldBlocks dst code.length)) (held : HeldScript u.mem R dst code)
    (none : flags.witness = true → Script.witnessProgram? code = none)
    (site : VerifySite (R.ran out' rows'.length cap') (verifyEntry + 1478) u)
    (next : ∀ v res, res = (if topTrue (stackItems rows) then witnessRule flags R.items else
        .error .evalFalse) →
      VerifyDone p H S base start R mine k (spendValue res) (spendStatus res) v →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  obtain ⟨-, witFlag, clean, -⟩ := flagMasks flags
  rw [← spend.flagsArg] at witFlag clean
  obtain ⟨a, bytes, truth, facts⟩ := h.top fixed
  have few := h.stack.fits
  have small := h.stack.small
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1478 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, pc, regs, same⟩ := secondTest (fixed.linked.work fixed.ses h.work) room hold
    h.stackBounds.1 h.stackBounds.2.1 (by omega) facts
  refine .code path ?_
  rw [← same] at h held
  by_cases yes : topTrue (stackItems rows) = true
  · rw [ite_eq_left (truth.mp yes)] at pc
    simp only [yes, ↓reduceIte] at next
    refine afterSuccess fixed h held (fun on => none ?_) clean ⟨pc, regs⟩ (fun ok v done => ?_)
      fun on some v done => ?_
    · by_contra off
      exact on (by rw [witnessFlag, witFlag, ite_eq_right off])
    · refine next v (.ok ()) ?_ done
      rw [witnessFlag, witFlag] at ok
      rcases ok with off | empty
      · cases wit : flags.witness
        · simp [witnessRule, wit]
        · rw [wit] at off
          exact absurd off (by decide)
      · simp [witnessRule, empty]
    · refine next v (.error .witnessUnexpected) ?_ done
      rw [witnessFlag, witFlag] at on
      cases wit : flags.witness
      · rw [wit] at on
        exact absurd rfl on
      · simp [witnessRule, wit, some]
  · rw [ite_eq_right (mt truth.mpr yes)] at pc
    simp only [yes, Bool.false_eq_true, ↓reduceIte] at next
    obtain ⟨pcU, g, m1⟩ := t
    dsimp only at *
    subst pc
    obtain ⟨w, path2, pcW, regsW, same2⟩ := secondFalse (fixed.linked.work fixed.ses h.work) regs
      fixed.errSome fixed.errWrite
    refine .code path2 (afterFailure (code := 2) fixed (same2.symm ▸ h.mark fixed 2#64 runAbove)
      held.small ⟨pcW, regsW⟩ ?_ fun v done => next v (.error .evalFalse) rfl done)
    rw [same2]
    exact (X86.StackReads.four ..).trans (by decide)

/-- The execution data and the pointer to the object are prepared. -/
private theorem prepare (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (heldCells R dst code.length) out cap rows out'
      cap' rows' (heldBlocks dst code.length)) (held : HeldScript u.mem R dst code)
    (site : VerifySite (R.ran out' rows'.length cap') (verifyEntry + 1392) u)
    (next : ∀ v, Regs (R.ran out' rows'.length cap') v.regs → v.pc = evalEntry →
      v.regs 1 = verifyEntry + 1476 →
      Regs (callRegs R (R.sp + 152#64) (R.sp + 472#64)) v.regs →
      HeldStage H S base start R mine k v.mem dst code.length out cap rows out' cap' rows'
        (heldBlocks dst code.length) → HeldScript v.mem R dst code → Served p lib post v) :
    Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  -- each step changes only the scratch space and the execution data
  have slots {os : List (Word × Nat)} {m heap : Memory}
      (h : VerifyStage H S base start R mine k m (heldCells R dst code.length) out cap rows out'
        cap' rows' (heldBlocks dst code.length)) (held : HeldScript m R dst code)
      (keep : Changes (spots R.sp os) m heap)
      (gap : ∀ o ∈ os, ∀ z ∈ vectorSlots, SlotsApart o z)
      (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216)
      (away : ∀ o ∈ os, ∀ z ∈ heldSlots, SlotsApart o z)
      (miss : ∀ o ∈ os, ∀ z ∈ [((152#64 : Word), 28)], SlotsApart o z) :
      VerifyStage H S base start R mine k heap (heldCells R dst code.length) out cap rows out'
        cap' rows' (heldBlocks dst code.length) ∧ HeldScript heap R dst code :=
    ⟨h.changes fixed keep gap fit (h.cells.changes keep
      (spots_apart fun o mem z mem' => away o mem z (heldSlots_all z mem'))),
      held.slots h fixed keep fit miss⟩
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1392 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨a, path, regsA, pcA, linkA, dstA, countA, keepA⟩ := thirdFirst
    (fixed.linked.work fixed.ses h.work) room hold
  obtain ⟨h1, held1⟩ := slots h held keepA (by decide) (by decide) (by decide) (by decide)
  refine .code path (clearSlot services.sha fixed h1.work ⟨pcA, rfl, linkA, (triedRegs regsA).1,
    fun _ _ => rfl⟩ (by decide) dstA countA (by decide) fun v back keepV => ?_)
  obtain ⟨h2, held2⟩ := slots h1 held1 keepV (by decide) (by decide) (by decide) (by decide)
  have regsV := backRegs regsA back triedOwn
  obtain ⟨pcU, g, m1⟩ := v
  obtain rfl : pcU = verifyEntry + 1414 := back.pc
  dsimp only at *
  obtain ⟨b, path, regsB, pcB, linkB, dstB, countB, keepB, cellB⟩ := thirdSecond
    (fixed.linked.work fixed.ses h2.work) room regsV
  obtain ⟨h3, held3⟩ := slots h2 held2 keepB (by decide) (by decide) (by decide) (by decide)
  refine .code path (clearSlot services.sha fixed h3.work ⟨pcB, rfl, linkB, (triedRegs regsB).1,
    fun _ _ => rfl⟩ (by decide) dstB countB (by decide) fun v back keepV => ?_)
  obtain ⟨h4, held4⟩ := slots h3 held3 keepV (by decide) (by decide) (by decide) (by decide)
  have object : readLE v.mem (R.sp + 8#64) 8 = R.sp + 152#64 :=
    (Cells.changes (vals := [(8#64, 8, R.sp + 152#64)]) (List.forall_mem_singleton.mpr cellB) keepV
      (spots_apart (by change ∀ o ∈ _, ∀ z ∈ [((8#64 : Word), 8)], _; decide))) _
        (List.mem_singleton_self _)
  have regsV := backRegs regsB back triedOwn
  obtain ⟨pcU, g, m1⟩ := v
  obtain rfl : pcU = verifyEntry + 1444 := back.pc
  dsimp only at *
  obtain ⟨c, path, regsC, pcC, linkC, args, keepC⟩ := thirdCall
    (fixed.linked.work fixed.ses h4.work) room regsV object
  obtain ⟨h5, held5⟩ := slots h4 held4 keepC (by decide) (by decide) (by decide) (by decide)
  have object' : readLE c.mem (R.sp + 8#64) 8 = R.sp + 152#64 :=
    (Cells.changes (vals := [(8#64, 8, R.sp + 152#64)]) (List.forall_mem_singleton.mpr object) keepC
      (spots_apart (by change ∀ o ∈ _, ∀ z ∈ [((8#64 : Word), 8)], _; decide))) _
        (List.mem_singleton_self _)
  exact .code path (next c regsC pcC linkC args
    { h5 with cells := List.forall_mem_cons.mpr ⟨object', h5.cells⟩ } held5)

/-- From the third call to the return. -/
theorem runRedeem (agrees : EvalAgrees) (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base start R)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (h : VerifyStage H S base start R mine (k + 23 * tokens) u.mem (heldCells R dst code.length)
      out cap rows out' cap' rows' (heldBlocks dst code.length))
    (held : HeldScript u.mem R dst code)
    (site : VerifySite (R.ran out' rows'.length cap') (verifyEntry + 1392) u)
    (simple : SimpleScript tokens code) (few : rows.length ≤ 1000)
    (none : flags.witness = true → Script.witnessProgram? code = none)
    (next : ∀ v, VerifyDone p H S base start R mine k
        (spendValue (redeemRule flags ctx R.items code (stackItems rows)))
        (spendStatus (redeemRule flags ctx R.items code (stackItems rows))) v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨-, -, -, plain⟩ := flagMasks flags
  rw [← spend.flagsArg] at plain
  refine prepare services fixed h held site fun c regsC pcC linkC args h1 held1 => ?_
  refine runScript agrees services fixed spend h1 pcC (triedRegs regsC).1 linkC args (by decide)
    (.inr (.inr rfl)) (heldInput h1 fixed held1) simple few plain
    (fun o mem => runFree
      ((show ∀ o ∈ evalSlots 472#64, SlotsApart o (8#64, 8) by decide) o mem)
      ((show ∀ o ∈ evalSlots 472#64, ∀ z ∈ heldSlots, SlotsApart o z by decide) o mem))
    (fun o mem => (runAbove o mem).2) fun v new cap1 rows1 back value status items keeps h2 => ?_
  have held2 := held1.after h1 fixed keeps fun r mem => (heldClear h1 fixed held1 mem).2
  have regsV := backRegs regsC back triedOwn
  obtain ⟨pcU, g, m1⟩ := v
  obtain rfl : pcU = verifyEntry + 1476 := back.pc
  dsimp only at *
  have linked := fixed.linked.work fixed.ses h2.work
  unfold redeemRule at next
  generalize Script.eval flags .base (ctx.signatureChecker Option.none Option.none) 0 code
    (stackItems rows) = result at *
  cases result with
  | error e =>
    obtain ⟨w, path, pcW, regsW, same⟩ := thirdFailed linked regsV value
    exact .code path (afterFailure fixed (same.symm ▸ h2) held.small ⟨pcW, regsW⟩ (same ▸ status)
      next)
  | ok stack =>
    obtain ⟨w, path, pcW, regsW, same⟩ := thirdPassed linked regsV value
    refine .code path (afterRun fixed spend (same.symm ▸ h2) (same.symm ▸ held2) none
      ⟨pcW, regsW⟩ fun v res eq done => next v ?_)
    rw [items stack rfl] at eq
    subst eq
    exact done

end BtcLean.Impl.ISA.RV64.CoreScriptHash
