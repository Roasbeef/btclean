import BtcLean.Impl.ISA.RV64.CoreEvalCheck
import BtcLean.Impl.ISA.RV64.CoreEvalTapCall

/-!
  # The operands of CHECKSIG in a tapscript on RV64

  The handler of CHECKSIG and CHECKSIGVERIFY finds the two operands on top of
  the stack and calls EvalChecksig. In a tapscript the call also passes the
  execution data and changes its budget. Behind the call the handler is the
  same as before tapscript.

  Checked claims:
  * `TapSigning.restart`: the objects of the Schnorr check carry over to a
    restarted state.
  * `tapOperands`: from the start of the handler to the return of the call,
    with the answer of the reference.
  * `tapAfter`: behind the call the handler pushes the answer or fails with
    the status.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open BtcLean.Script (Context ExecState SpendContext)
open BtcLean.Script.Interpreter (checkSignature)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out : Word} {E E' : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row second : StackRow}
  {P : SchnorrPlaces} {ctx : SpendContext} {input : TxIn} {output : TxOut}
  {annex : Option (List UInt8)} {leaf : Hash256} {c : Context} {s s' : ExecState}
  {encode : Point → Vector UInt8 64} {exec : Word} {single : Option (List UInt8)}

/-- The facts hold from their own memory on. -/
theorem ExecHeld.self (h : ExecHeld start m exec single s) : ExecHeld m m exec single s :=
  { h with still := fun _ _ _ _ => rfl }

/-- Facts from a later start hold from the old start if the fields that
EvalScript does not change kept their bytes. -/
theorem ExecHeld.rebase (h : ExecHeld m heap exec single s)
    (old : ExecHeld start m exec single s') :
    ExecHeld start heap exec single s :=
  { h with still := fun z mem x hit => (h.still z mem x hit).trans (old.still z mem x hit) }

/-- The objects of the Schnorr check hold for a call with the same checker,
execution data and output hash, from a later memory on. -/
theorem TapSigning.restart
    (h : TapSigning p H lib S base start E P ctx input output annex leaf c encode)
    (held : ExecHeld start m E.exec E.single s) (checker : E'.checker = E.checker)
    (execAt : E'.exec = E.exec) (single : E'.single = E.single) :
    TapSigning p H lib S base m E' P ctx input output annex leaf c encode := by
  refine ⟨h.curve, h.checker, h.this.trans checker.symm, h.spend, execAt ▸ h.even, ?_, ?_, ?_,
    ?_, fun a some => ?_, ?_, single ▸ h.single⟩ <;> rw [execAt]
  · have := held.read 0#64 1 ⟨(0#64, 33), by simp [execStill], by decide⟩
    rw [BitVec.add_zero] at this
    rw [this]
    exact h.hashed
  · rw [held.argument 1#64 32#64 ⟨(0#64, 33), by simp [execStill], by decide⟩]
    exact h.hash
  · rw [held.read 40#64 1 ⟨(40#64, 40), by simp [execStill], by decide⟩]
    exact h.checked
  · rw [held.read 41#64 1 ⟨(40#64, 40), by simp [execStill], by decide⟩]
    exact h.present
  · rw [held.argument 42#64 32#64 ⟨(40#64, 40), by simp [execStill], by decide⟩]
    exact h.annexed a some
  · rw [held.read 74#64 1 ⟨(40#64, 40), by simp [execStill], by decide⟩]
    exact h.init

/-- From the start of the handler of CHECKSIG in a tapscript to the return of
EvalChecksig. The call has the answer of the reference, keeps the opcode in
the frame and leaves the new budget in the execution data. -/
theorem tapOperands {table tx cache : Word} {pair : Nat → Nat → Vector UInt8 64} {op : Word}
    {u : State} {post : State → Prop}
    (around : EvalAround p H lib S base start cell E table tx cache ctx c encode pair)
    (exec : EvalExec S E) (tap : c.sigVersion = .tapscript)
    (objects : TapSigning p H lib S base start E P ctx input output annex leaf c encode)
    (held : ExecHeld start u.mem E.exec E.single s)
    (weight : 0 ≤ s.validationWeight ∧ s.validationWeight < 2 ^ 63)
    (h : Stage H S base start E mine k u.mem n old room last out cap
      (rows ++ [second] ++ [row]) [])
    (site : EvalSite E (evalEntry + 2240) u)
    (opcode : readLE u.mem (E.sp + 204#64) 4 = op)
    (next : ∀ v returned, v.pc = evalEntry + 7352 → EvalHold E v.regs → v.regs 20 = third →
      v.regs 10 = (if returned then 1 else 0) →
      readLE v.mem (E.sp + 204#64) 4 = op →
      (∀ e, checkSignature c s second.bytes row.bytes = .error e →
        returned = false ∧ readLE v.mem E.err 4 = word (Spend.statusCode e).toNat) →
      (∀ bit s', checkSignature c s second.bytes row.bytes = .ok (bit, s') →
        returned = true ∧ readLE v.mem (E.sp + 202#64) 1 = (if bit then 1#64 else 0#64) ∧
        s' = { s with
          validationWeight := X86.TapCheckSig.budgetAfter second.bytes s.validationWeight }) →
      ExecHeld start v.mem E.exec E.single
        { s with
          validationWeight := X86.TapCheckSig.budgetAfter second.bytes s.validationWeight } →
      Stage H S base start E mine k v.mem n old room last out cap (rows ++ [second] ++ [row]) [] →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := around.fixed
  have tap3 : E.version = 3#64 := by rw [around.versionArg, tap]; rfl
  have room' := fixed.frame.room fixed.ses
  have linked := fixed.linked.work fixed.ses h.work
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have up : nextPlace out (rows ++ [second]) = nextPlace out rows + 24#64 := by
    rw [nextPlace, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
    exact congrArg (out + ·) (X86.Counts.add (24 * rows.length) 24).symm
  have up' : out + word (24 * (rows.length + 1)) = nextPlace out rows + 24#64 := by
    rw [nextPlace, BitVec.add_assoc]
    exact congrArg (out + ·) (X86.Counts.add (24 * rows.length) 24).symm
  obtain ⟨-, end_, few, -, -, -⟩ := h.top fixed
  rw [up, BitVec.add_assoc] at end_
  rw [List.length_append, List.length_singleton] at few
  have size : E.execSize = 121 := ite_eq_left tap3
  have execOut := exec.apart
  rw [size] at execOut
  obtain ⟨v, path, pcV, memV, holdV, r20, r6, r15⟩ := checkFound linked site.hold readVec
    fixed.vecEven (fixed.third.now h.work) fixed.third.read h.stack.first end_ rfl (by omega)
  rw [← site.pc] at path
  refine .code path ?_
  rw [← memV] at h opcode linked held
  obtain ⟨w, path, keep, holdW, r20W, args⟩ := tapCheckEnter (r := v.regs) linked room' holdV
    h.cells r20 r6 r15 rfl (by omega)
  rw [← pcV] at path
  refine .code path ?_
  obtain ⟨pcW, link, x10, x11, -, -, x14, x15, x16, x17, errAt, outAt⟩ := args
  have stage := h.changes fixed keep (by decide) (by decide)
  have code : readLE w.mem (E.sp + 204#64) 4 = op := by
    refine (keep.read (Clear.apart (r := (E.sp + 204#64, 4)) (List.forall_mem_map.mpr
      fun o mem => SlotsApart.spots (s := (204#64, 4)) ?_))).trans opcode
    exact (show ∀ o ∈ checkSlots, SlotsApart o (204#64, 4) by decide) o mem
  have heldW : ExecHeld start w.mem E.exec E.single s := by
    refine held.changes keep fun q mem => ?_
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact execOut.mono (E.slot o.1 o.2 ((show ∀ o ∈ checkSlots,
      (o.1 + 65776#64).toNat + o.2 ≤ 67520 by decide) o own))
  refine Stage.tapCheck around exec tap objects heldW weight stage (i := rows.length)
    (j := rows.length + 1) (second := second) (row := row) (by simp) (by simp) (by simp)
    (by simp) (.inl rfl) (by decide) pcW holdW.all.1 link x10 (x11.trans up'.symm) x14 x15 x16
    x17 errAt outAt fun z returned siteZ al keepZ errs oks heldZ stageZ => ?_
  exact next z returned siteZ.pc (holdW.back siteZ) ((siteZ.kept 20 (by simp [saved])).trans r20W)
    al ((tap_opcode fixed exec tap3 (.inl rfl) keepZ).trans code) errs oks heldZ stageZ

/-- Behind the call of EvalChecksig the handler of CHECKSIG or
CHECKSIGVERIFY pushes a true answer of the call or fails with the status that
the call left. -/
theorem tapAfter {returned : Bool} {code op : Nat} {v : State} {post : State → Prop}
    (answers : Answers p H S base) (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 2) v.mem n old room last out cap
      (rows ++ [second] ++ [row]) []) (few : rows.length ≤ 1100)
    (pc : v.pc = evalEntry + 7352) (hold : EvalHold E v.regs) (r20 : v.regs 20 = third)
    (answer : v.regs 10 = if returned then 1 else 0)
    (named : op = 0xac ∨ op = 0xad) (opcode : readLE v.mem (E.sp + 204#64) 4 = word op)
    (good : returned = true → ∃ bit, readLE v.mem (E.sp + 202#64) 1 =
      (if bit then 1#64 else 0#64) ∧
      Answering p H lib post S base start E mine k n 0xac 13 op bit (stackItems rows))
    (bad : returned = false → readLE v.mem E.err 4 = word code ∧
      Failing p H lib post S base start E mine k code) :
    Served p lib post v := by
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE v.mem (E.sp + o) i = w := h.cells _ mem
  obtain ⟨t, path, rest⟩ := checkReturned (r := v.regs) (altLo := E.altFirst)
    (altHi := E.altLast) (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses) hold
    answer (cell 336#64 8 _ (by simp [EvalCall.cells])) (cell 344#64 8 _ (by simp [EvalCall.cells]))
  rw [← pc] at path
  refine .code path ?_
  cases returned
  · obtain ⟨status, failing⟩ := bad rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at rest
    have same : t.mem = v.mem := rest.2.2.2.2.2
    exact failing t v.regs n old room last out cap _ hold (same.symm ▸ rest) (same.symm ▸ status)
      (same.symm ▸ h.fewer (j := 2))
  · obtain ⟨bit, byte, answering⟩ := good rfl
    simp only [↓reduceIte] at rest
    obtain ⟨pcT, holdT, r20T, same⟩ := rest
    exact checkRemove answers fixed (same.symm ▸ h) few ⟨pcT, holdT⟩ (r20T.trans r20)
      (same.symm ▸ byte) named (same.symm ▸ opcode) answering

end BtcLean.Impl.ISA.RV64.CoreEval
