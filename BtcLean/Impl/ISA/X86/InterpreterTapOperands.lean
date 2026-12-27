import BtcLean.Impl.ISA.X86.InterpreterCheck
import BtcLean.Impl.ISA.X86.InterpreterTapCall

/-!
  # The operands of CHECKSIG in a tapscript on x86-64

  The handler of OP_CHECKSIG and OP_CHECKSIGVERIFY finds both operands and
  calls EvalChecksig in every version. This module joins the common code
  before the call with the proof of the call in a tapscript. It also moves
  the facts about the execution data between the start of EvalScript and a
  later point.

  Checked claims:
  * `ExecHeld.self`, `ExecHeld.rebase`: the execution data may be compared
    with a later memory.
  * `TapSigning.restart`: the objects of the Schnorr check hold from a later
    memory on.
  * `tapOperands`: from its first instruction the handler reaches the code
    behind the call with the reference answer.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig (span_part)
open BtcLean.Script (Context ExecState CheckContext)
open BtcLean.Script.Interpreter (checkSignature)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out exec : Word} {E E' : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row second : StackRow} {single : Option (List UInt8)}
  {s s' : ExecState} {P : SchnorrPlaces} {ctx : CheckContext} {input : TxIn} {output : TxOut}
  {annex : Option (List UInt8)} {leaf : Hash256} {c : Context}
  {encode : Point → Vector UInt8 64}

/-- The execution data agrees with its own memory as the start. -/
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

/-- The handler of CHECKSIG and CHECKSIGVERIFY in a tapscript from its first
instruction to the code behind the call, with the reference answer. -/
theorem tapOperands {table tx cache : Word} {pair : Nat → Nat → Vector UInt8 64} {op : Word}
    {u : State} {post : State → Prop}
    (around : EvalAround p H lib S base start fs E table tx cache ctx c encode pair)
    (exec : EvalExec S E) (tap : c.sigVersion = .tapscript)
    (objects : TapSigning p H lib S base start E P ctx input output annex leaf c encode)
    (held : ExecHeld start u.mem E.exec E.single s)
    (weight : 0 ≤ s.validationWeight ∧ s.validationWeight < 2 ^ 63)
    (h : Stage H S base start E mine k u.mem n old room last out cap
      (rows ++ [second] ++ [row]) [])
    (site : EvalSite fs E (evalEntry + 3420) u)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = op)
    (next : ∀ v returned, CallSite (E.sp - 32#64) fs u.regs (evalEntry + 13704) v →
      (v.regs 0).truncate 8 = (if returned then 1#8 else 0#8) →
      readLE v.mem (E.sp + 180#64) 4 = op →
      (∀ e, checkSignature c s second.bytes row.bytes = .error e →
        returned = false ∧ readLE v.mem E.err 4 = word (Spend.statusCode e).toNat) →
      (∀ bit s', checkSignature c s second.bytes row.bytes = .ok (bit, s') →
        returned = true ∧ readLE v.mem (E.sp + 178#64) 1 = (if bit then 1#64 else 0#64) ∧
        s' = { s with
          validationWeight := TapCheckSig.budgetAfter second.bytes s.validationWeight }) →
      ExecHeld start v.mem E.exec E.single
        { s with validationWeight := TapCheckSig.budgetAfter second.bytes s.validationWeight } →
      Stage H S base start E mine k v.mem n old room last out cap (rows ++ [second] ++ [row]) [] →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := around.fixed
  have tap3 : E.version = 3#64 := by rw [around.versionArg, tap]; rfl
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE u.mem (E.sp + o) i = w := h.cells _ mem
  have vecAt := cell 160#64 8 E.vec (by simp [EvalCall.cells])
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have up : nextPlace out (rows ++ [second]) = nextPlace out rows + 24#64 := by
    rw [nextPlace, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
    exact congrArg (out + ·) (Counts.add (24 * rows.length) 24).symm
  obtain ⟨-, end_, few, -, -, -⟩ := h.top fixed
  rw [up, BitVec.add_assoc] at end_
  rw [List.length_append, List.length_singleton] at few
  have dataAt := cell 88#64 8 E.codeStart (by simp [EvalCall.cells])
  have stopAt := cell 144#64 8 E.stop (by simp [EvalCall.cells])
  have flagsAt := cell 104#64 4 E.flags (by simp [EvalCall.cells])
  have errAt := cell 152#64 8 E.err (by simp [EvalCall.cells])
  have versionAt := cell 168#64 4 E.version (by simp [EvalCall.cells])
  have checkerAt := cell 72#64 8 E.checker (by simp [EvalCall.cells])
  have execAt := cell 80#64 8 E.exec (by simp [EvalCall.cells])
  have size : E.execSize = 121 := ite_eq_left tap3
  have execOut := exec.apart
  rw [size] at execOut
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, heap, keep, call, r7, r6, -, -, r9, a1, a2, a3, a4, r8⟩ :=
    checkEnter (f := f) (fs := fsV) linked room' top frame vecAt readVec h.stack.first end_ rfl
      (by omega) dataAt stopAt flagsAt errAt versionAt checkerAt execAt
  have staged := h.changes fixed keep (by decide) (by decide)
  have link : Changes (spots E.sp [(18446744073709551576#64, 8)]) heap w.mem := by
    rw [call.mem, show E.sp - 32#64 - 8 = E.sp + 18446744073709551576#64 by bv_omega]
    exact storeLE_changes
  have stage := staged.changes fixed link (by decide) (by decide)
  have code : readLE w.mem (E.sp + 180#64) 4 = op := by
    refine (link.read (Clear.apart (r := (E.sp + 180#64, 4)) (List.forall_mem_singleton.mpr
      (SlotsApart.spots (r := (18446744073709551576#64, 8)) (s := (180#64, 4))
        (by decide))))).trans ?_
    refine (keep.read (Clear.apart (r := (E.sp + 180#64, 4)) (List.forall_mem_map.mpr
      fun o mem => SlotsApart.spots (s := (180#64, 4)) ?_))).trans opcode
    exact (show ∀ o ∈ checkSlots, SlotsApart o (180#64, 4) by decide) o mem
  have heldW : ExecHeld start w.mem E.exec E.single s := by
    refine (held.changes keep fun q mem => ?_).changes link fun q mem => ?_
    · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
      exact execOut.mono (E.slot o.1 o.2 ((show ∀ o ∈ checkSlots,
        (o.1 + 65760#64).toNat + o.2 ≤ 67616 by decide) o own))
    · simp only [spots, List.map_cons, List.map_nil, List.mem_singleton] at mem
      rw [mem]
      exact execOut.mono (E.slot 18446744073709551576#64 8 (by decide))
  refine .code path (Stage.tapCheck around exec tap objects heldW weight stage
    (i := rows.length) (j := (rows ++ [second]).length) (second := second) (row := row) (by simp)
    (by simp) (by simp) (by simp)
    (.inl rfl) (by decide) call (path.direction.trans df) r7 (r6.trans up.symm) r8 r9 a1 a2 a3 a4
    fun v returned siteV al codeV errs oks heldV stageV => ?_)
  exact next v returned siteV al
    ((tap_opcode fixed exec tap3 (.inl rfl) stage.work codeV).trans code) errs
    oks heldV stageV

end BtcLean.Impl.ISA.X86.Interpreter
