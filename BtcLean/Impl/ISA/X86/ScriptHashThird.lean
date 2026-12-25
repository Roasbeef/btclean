import BtcLean.Impl.ISA.X86.ScriptHashAccepted
import BtcLean.Impl.ISA.X86.ScriptHashPop
import BtcLean.Impl.ISA.X86.ScriptHashRun
import BtcLean.Impl.ISA.X86.ScriptHashSecondCode
import BtcLean.Impl.ISA.X86.ScriptHashThirdCode
import BtcLean.Impl.ISA.X86.ScriptHashTopState

/-!
  # The run of the redeem script on x86-64

  Checked claims:
  * From the third EvalScript call to the return the verdict and the status
    are the reference ones for the redeem script and the rest of the stack.
  * This holds for any end after a true top element, so also for a nested
    witness program.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (SimpleScript)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Script (SpendContext SpendError castToBool)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs out out' table tx cache dst x status : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k cap cap' tokens : Nat} {rows rows' : List StackRow}
  {u : State} {post : State → Prop} {ctx : SpendContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {code : List UInt8} {last : Except SpendError Unit} {need : Nat}

/-- The ranges of the call miss the object and the bytes of the script. -/
private theorem heldClear
    (h : HeldStage H S base start R mine k m dst code.length out cap rows out' cap' rows'
      (heldBlocks dst code.length))
    (fixed : VerifyFixed p H lib S base start fs R) (held : HeldScript m R dst code)
    {g : Nat → Word} {ret : Word} {r : Word × Nat}
    (mem : r ∈ (R.eval g ret (stackBlocks out cap rows) (R.sp + 240#64) dst code 560#64).ranges) :
    Apart r (R.sp + 240#64, 32) ∧ Apart r (dst, code.length) := by
  have slot (o : Word × Nat) (fit : (o.1 + 68560#64).toNat + o.2 ≤ 69328)
      (gap : SlotsApart o (240#64, 32)) :
      Apart (R.sp + o.1, o.2) (R.sp + 240#64, 32) ∧
        Apart (R.sp + o.1, o.2) (dst, code.length) :=
    ⟨gap.spots, h.heldAway held.short (fixed.slot o.1 o.2 fit)
      (gap.spots.mono_right (.head (by decide)))⟩
  have inside := fixed.slot 240#64 32 (by decide)
  rw [eval_ranges] at mem
  simp only [List.mem_cons] at mem
  rcases mem with rfl | rfl | rfl | rfl | mem
  · exact slot (18446744073709483984#64, 67616) (by decide) (by decide)
  · exact slot (112#64, 24) (by decide) (by decide)
  · have gap := fixed.errSlots (os := [(240#64, 32)]) (by decide) _ (List.mem_singleton_self _) _
      (List.mem_singleton_self _)
    exact ⟨gap, h.heldAway held.short fixed.errInside (gap.mono_right (.head (by decide)))⟩
  · exact slot (560#64, 40) (by decide) (by decide)
  · exact ⟨(h.away inside r (List.mem_append_left _ mem)).symm,
      h.heldApart fixed held.short (List.mem_append_left _ mem)⟩

/-- The script is an input of the call. -/
private theorem heldInput
    (h : HeldStage H S base start R mine k m dst code.length out cap rows out' cap' rows'
      (heldBlocks dst code.length))
    (fixed : VerifyFixed p H lib S base start fs R) (held : HeldScript m R dst code)
    {g : Nat → Word} {ret : Word} :
    ScriptInput p H m (R.eval g ret (stackBlocks out cap rows) (R.sp + 240#64) dst code
      560#64).ranges (R.sp + 240#64) dst code :=
  ⟨h.heldAt fixed held, h.work.owned (r := (R.sp + 240#64, 32)) ⟨S, List.mem_cons_self,
    fixed.slot 240#64 32 (by decide)⟩, h.work.owned (r := (dst, code.length))
    (heldInside fixed held.short), fun _ mem => (heldClear h fixed held mem).1,
    fun _ mem => (heldClear h fixed held mem).2⟩

/-- After a redeem script that leaves `stack` with a true top, the call ends
with the result `last` within `need` storage requests. -/
structure RedeemEnds (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (fs : Word) (R : VerifyCall) (code : List UInt8)
    (stack : List (List UInt8)) (last : Except SpendError Unit) (need : Nat) : Prop where
  /-- The rest of the call. -/
  run : ∀ {dst out out' : Word} {mine : List (Word × Nat)} {k cap cap' : Nat}
    {rows rows' : List StackRow} {u : State} {post : State → Prop}, stackItems rows = stack →
    HeldStage H S base start R mine (k + need) u.mem dst code.length out cap rows out' cap' rows'
      (heldBlocks dst code.length) →
    HeldScript u.mem R dst code → RunSite fs R (verifyEntry + 2760) u → u.regs 13 = out →
    u.regs 3 = out + word (24 * rows.length) → u.regs 14 = out' →
    (∀ v, VerifyDone p H S base start fs R mine k (spendValue last) (spendStatus last) v →
      Served p lib post v) → Served p lib post u

/-- The verdict once the redeem script is known, if the call ends with `last`
after a true top. The rest of the stack is `rest`. -/
def redeemWith (last : Except SpendError Unit) (flags : Script.Flags) (ctx : SpendContext)
    (code : List UInt8) (rest : List (List UInt8)) : Except SpendError Unit :=
  match Script.eval flags .base (ctx.signatureChecker none none) 0 code rest with
  | .error e => .error (.script e)
  | .ok stack => if topTrue stack then last else .error .evalFalse

/-- If the redeem script is not a witness program, only the rule for an
unexpected witness is left. -/
theorem witnessEnds (fixed : VerifyFixed p H lib S base start fs R)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (none : flags.witness = true → Script.witnessProgram? code = none)
    (stack : List (List UInt8)) :
    RedeemEnds p H lib S base start fs R code stack (witnessRule flags R.items) 0 := by
  refine ⟨fun {dst out out' mine k cap cap' rows rows' u post} _ h held site _ _ _ next => ?_⟩
  obtain ⟨-, witFlag, clean, -⟩ := flagMasks flags
  rw [← spend.flagsArg] at witFlag clean
  refine afterSuccess fixed h held (fun on => none ?_) clean site (fun ok v done => ?_)
    fun on some v done => ?_
  · by_contra off
    exact on (by rw [witnessFlag, witFlag, ite_eq_right off])
  · refine next v ?_
    rw [witnessFlag, witFlag] at ok
    have result : witnessRule flags R.items = .ok () := by
      rcases ok with off | empty
      · cases wit : flags.witness
        · simp [witnessRule, wit]
        · rw [wit] at off
          exact absurd off (by decide)
      · simp [witnessRule, empty]
    rw [result]
    exact done
  · refine next v ?_
    rw [witnessFlag, witFlag] at on
    have result : witnessRule flags R.items = .error .witnessUnexpected := by
      cases wit : flags.witness
      · rw [wit] at on
        exact absurd rfl on
      · simp [witnessRule, wit, some]
    rw [result]
    exact done

/-- The end after the redeem script has run without an error. -/
private theorem afterRun (fixed : VerifyFixed p H lib S base start fs R)
    (h : HeldStage H S base start R mine (k + need) u.mem dst code.length out cap rows out' cap'
      rows' (heldBlocks dst code.length)) (held : HeldScript u.mem R dst code)
    (ends : RedeemEnds p H lib S base start fs R code (stackItems rows) last need)
    (site : RunSite fs R (verifyEntry + 2672) u) (r13 : u.regs 13 = out)
    (r3 : u.regs 3 = out + word (24 * rows.length)) (r14 : u.regs 14 = out')
    (next : ∀ v res, res = (if topTrue (stackItems rows) then last else .error .evalFalse) →
      VerifyDone p H S base start fs R mine k (spendValue res) (spendStatus res) v →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨a, bytes, truth, facts⟩ := h.top fixed
  have few := h.stack.fits
  have small := h.stack.small
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨⟨pcE, tls, df, r4, r5, r15⟩, r12⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, regs, same⟩ := secondTest (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) room r5 r13 r3 (by omega)
    (h.cells (56#64, 8, out' + word (24 * rows'.length)) (by
      simp [heldCells, placeCells, swapCells])) facts
  have dfT := path.direction.trans df
  have reg (j : Nat) (other : j ∉ secondRegs) : t.regs j = r j := regs j other
  refine .code path ?_
  by_cases yes : topTrue (stackItems rows) = true
  · rw [ite_eq_left (truth.mp yes)] at pcT
    simp only [yes, ↓reduceIte] at next
    exact ends.run rfl (same.symm ▸ h) (same.symm ▸ held)
      ⟨⟨pcT, tlsT, dfT, (reg 4 (by decide)).trans r4, (reg 5 (by decide)).trans r5,
        (reg 15 (by decide)).trans r15⟩, lowByte_eq (reg 12 (by decide)) r12⟩
      ((reg 13 (by decide)).trans r13) ((reg 3 (by decide)).trans r3)
      ((reg 14 (by decide)).trans r14) fun v done => next v last rfl done
  · rw [ite_eq_right (mt truth.mpr yes)] at pcT
    simp only [yes, Bool.false_eq_true, ↓reduceIte] at next
    obtain ⟨pcU, g, f', m', fs'⟩ := t
    dsimp only at *
    subst pcT tlsT same
    obtain ⟨-, w, path2, pcW, tlsW, regs2, same⟩ := secondFalse (f := f') (r := g) (fs := fs')
      (fixed.linked.work fixed.ses h.work) ((reg 15 (by decide)).trans r15) fixed.errSome
      fixed.errOwn
    have h2 := (h.fewer (j := need)).mark fixed 2#64 fun o mem => (heldAbove o mem).2.2
    refine .code path2 (afterFailure (code := 2) fixed (same.symm ▸ h2) held.small ⟨pcW, tlsW,
      path2.direction.trans dfT, (regs2 4).trans ((reg 4 (by decide)).trans r4),
      (regs2 5).trans ((reg 5 (by decide)).trans r5),
      (regs2 15).trans ((reg 15 (by decide)).trans r15)⟩
      ((regs2 13).trans ((reg 13 (by decide)).trans r13))
      ((regs2 3).trans ((reg 3 (by decide)).trans r3))
      ((regs2 14).trans ((reg 14 (by decide)).trans r14)) ?_ fun v done =>
        next v (.error .evalFalse) rfl done)
    rw [same]
    exact (StackReads.four ..).trans (by decide)

/-- From the third call to the return, for any end after a true top. -/
theorem runRedeemWith (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base start fs R)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (h : HeldStage H S base start R mine (k + need + 23 * tokens) u.mem dst code.length out cap rows
      out' cap' rows' (heldBlocks dst code.length)) (held : HeldScript u.mem R dst code)
    (site : RunSite fs R (verifyEntry + 2524) u) (r14 : u.regs 14 = out')
    (simple : SimpleScript tokens code) (few : rows.length ≤ 1000)
    (ends : ∀ stack, Script.eval flags .base (ctx.signatureChecker none none) 0 code
      (stackItems rows) = .ok stack → RedeemEnds p H lib S base start fs R code stack last need)
    (next : ∀ v, VerifyDone p H S base start fs R mine k
        (spendValue (redeemWith last flags ctx code (stackItems rows)))
        (spendStatus (redeemWith last flags ctx code (stackItems rows))) v →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨-, -, -, plain⟩ := flagMasks flags
  rw [← spend.flagsArg] at plain
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨⟨pcE, tls, df, r4, r5, r15⟩, r12⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, c, path, pcC, tlsC, c4, c5, c15, c14, c12, args, keep, pushed⟩ := redeemCall
    (f := f) (fs := fsU) (obj := R.sp + 240#64) (checker := R.checker) (flags := R.flags)
    (fixed.linked.work fixed.ses h.work) room r4 r5 r15 (fun v mem =>
      h.cells v (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl <;>
          simp [heldCells, placeCells, swapCells, ruleCells, VerifyCall.cells]))
  have gap : ∀ o ∈ [((18446744073709551592#64 : Word), 16), (16#64, 8), (560#64, 128)],
      ∀ z ∈ heldSlots, SlotsApart o z := by decide
  have h1 := h.changes fixed keep (by decide) (by decide) (h.cells.changes keep
    (spots_apart fun o mem z mem' => gap o mem z (heldSlots_all z mem')))
  have held1 := held.slots h fixed keep (by decide) (by decide)
  refine .code path (runScript services fixed spend h1 pcC c4 tlsC (path.direction.trans df) args
    pushed (by decide) (.inr (.inr rfl)) (heldInput h1 fixed held1) simple few plain
    (fun o mem z mem' => (show ∀ o ∈ evalSlots 560#64, ∀ z ∈ heldSlots, SlotsApart o z by decide) o
      mem z (heldSlots_all z mem')) (fun o mem => (heldAbove o mem).2.2)
    fun v new cap1 rows1 back value status items keeps h2 => ?_)
  have held2 := held1.after h1 fixed keeps fun r mem => (heldClear h1 fixed held1 mem).2
  obtain ⟨pcV, v4, keptV, tlsV, dfV⟩ := back
  rw [calleeSaved_all] at keptV
  obtain ⟨-, v5, v12, -, v14, v15⟩ := keptV
  obtain ⟨pcU, g, f', m', fs'⟩ := v
  dsimp only at *
  subst pcV tlsV
  obtain ⟨b0, b1, -⟩ := h2.stackBounds
  have linked := fixed.linked.work fixed.ses h2.work
  unfold redeemWith at next
  generalize Script.eval flags .base (ctx.signatureChecker Option.none Option.none) 0 code
    (stackItems rows) = result at *
  cases result with
  | error e =>
    obtain ⟨-, w, path2, pcW, tlsW, w4, w5, w15, w14, w12, w3, w13, same⟩ := redeemReturn
      (ok := False) (f := f') (r := g) (fs := fs') linked room v4 (v5.trans c5)
      (value.trans (by simp [verdictWord])) b0 b1
    exact .code path2 (afterFailure fixed (same.symm ▸ h2.fewer (j := need)) held.small ⟨pcW, tlsW,
      path2.direction.trans dfV, w4, w5, w15.trans (v15.trans c15)⟩ w13 w3
      (w14.trans (v14.trans (c14.trans r14))) (same ▸ status) next)
  | ok stack =>
    obtain ⟨-, w, path2, pcW, tlsW, w4, w5, w15, w14, w12, w3, w13, same⟩ := redeemReturn
      (ok := True) (f := f') (r := g) (fs := fs') linked room v4 (v5.trans c5)
      (value.trans (by simp [verdictWord])) b0 b1
    have ends' := ends stack rfl
    rw [← items stack rfl] at ends'
    refine .code path2 (afterRun fixed (same.symm ▸ h2) (same.symm ▸ held2) ends'
      ⟨⟨pcW, tlsW, path2.direction.trans dfV, w4, w5, w15.trans (v15.trans c15)⟩,
        lowByte_eq (w12.trans (v12.trans c12)) r12⟩ w13 w3 (w14.trans (v14.trans (c14.trans r14)))
      fun v res eq done => next v ?_)
    rw [items stack rfl] at eq
    subst eq
    exact done

/-- From the third call to the return, for a redeem script that is not a
witness program. -/
theorem runRedeem (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base start fs R)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (h : HeldStage H S base start R mine (k + 23 * tokens) u.mem dst code.length out cap rows out'
      cap' rows' (heldBlocks dst code.length)) (held : HeldScript u.mem R dst code)
    (site : RunSite fs R (verifyEntry + 2524) u) (r14 : u.regs 14 = out')
    (simple : SimpleScript tokens code) (few : rows.length ≤ 1000)
    (none : flags.witness = true → Script.witnessProgram? code = none)
    (next : ∀ v, VerifyDone p H S base start fs R mine k
        (spendValue (redeemRule flags ctx R.items code (stackItems rows)))
        (spendStatus (redeemRule flags ctx R.items code (stackItems rows))) v →
      Served p lib post v) : Served p lib post u :=
  runRedeemWith (need := 0) services fixed spend h held site r14 simple few
    (fun stack _ => witnessEnds fixed spend none stack) next

end BtcLean.Impl.ISA.X86.ScriptHash
