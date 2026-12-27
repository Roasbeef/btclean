import BtcLean.Impl.ISA.Spend.NumberCases
import BtcLean.Impl.ISA.X86.InterpreterBinary
import BtcLean.Impl.ISA.X86.InterpreterThrows

/-!
  # A binary opcode with a number that is too long on x86-64

  Core reads the lower operand first, as the reference does.

  Checked claims:
  * `binaryThrows`: the thirteen binary arithmetic opcodes end the script
    with the status 1 if one operand has more than four bytes.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Context ExecState Opcode ScriptNum.read)
open BtcLean.Script.Interpreter (binary readNumber)
open BtcLean.Secp256k1 (Point)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {u : State} {post : State → Prop}
  {front : List StackRow} {lower upper : StackRow}

/-- Two operands of which one is too long. -/
private theorem binaryBad (throwing : Throwing p H F lib S base) (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 3) u.mem n old room last out cap
      (front ++ [lower] ++ [upper]) [])
    (site : EvalSite fs E (evalEntry + 2304) u) (few : front.length ≤ 3999998)
    (bad : ScriptNum.read false 4 lower.bytes = none ∨
      (∃ a, ScriptNum.read false 4 lower.bytes = some a) ∧
        ScriptNum.read false 4 upper.bytes = none)
    (done : Failing p H lib post S base start fs E mine k 1) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have vecCell {heap : Memory} {rows' : List StackRow}
      (stage : Stage H S base start E mine (k + 3) heap n old room last out cap rows' []) :
      readLE heap (E.sp + 160#64) 8 = E.vec :=
    stage.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have size : (front ++ [lower] ++ [upper]).length = front.length + 2 := by simp
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, g, keep, call, to_, from_, two, one, g3, g5, g12⟩ := binaryEnter
    (f := f) (fs := fsV) (fixed.linked.work fixed.ses h.work) room' top frame (vecCell h) readVec
    h.stack.first (size ▸ h.stack.last) (by omega)
    (h.cells (67#64, 1, 0) (by simp [EvalCall.cells]))
  have h := h.changes fixed keep (by decide) (by decide)
  have h := h.changes fixed (link_changes call) (by decide) (by decide)
  refine .code path ?_
  replace script := g12.trans script
  rcases bad with bad | ⟨⟨a, good⟩, bad⟩
  · exact h.numberThrow throwing helpers fixed (by decide) call (path.direction.trans df)
      (i := front.length) (limit := 4) (by simp) from_ one (by simpa using bad) g5 script done
  refine h.numberCall helpers fixed call (path.direction.trans df)
    (by decide) (o := 224#64) (i := front.length) (limit := 4) (v := a) (by decide) (by decide)
    to_ (by simp) from_ two one (by decide) (by simpa using good) fun w site _ _ h => ?_
  clear call keep path to_ from_ two one top frame df
  -- the upper operand
  have regs := calleeSaved_all.mp site.kept
  replace script := regs.2.2.1.trans script
  replace g3 := regs.1.trans g3
  replace g5 := regs.2.1.trans g5
  obtain ⟨pc, r, f, m, fsW⟩ := w
  obtain ⟨pcE, top, -, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, g, keep, call, -, from_, -, one, g5', g12⟩ := binaryNext
    (f := f) (fs := fsW) (count := front.length + 1) (fixed.linked.work fixed.ses h.work) room'
    top g5 g3 (vecCell h) readVec h.stack.first (size ▸ h.stack.last) (by omega)
  have h := h.changes fixed keep (by decide) (by decide)
  have h := h.changes fixed (link_changes call) (by decide) (by decide)
  exact .code path (h.numberThrow throwing helpers fixed (by decide) call (path.direction.trans df)
    (i := front.length + 1) (limit := 4) (by simp) from_ one (by simpa using bad) g5'
    (g12.trans script) done)

/-- The check of the top never reports a number. -/
private theorem verify_other {t : ExecState} {e : Script.ScriptError} (h : e ≠ .invalidNumber) :
    Script.Interpreter.verifyTop e t ≠ .error .invalidNumber := by
  unfold Script.Interpreter.verifyTop
  split
  · simp
  · split <;> simp [h]

/-- One operand of a binary opcode is too long. -/
theorem binaryThrows {op : UInt8} (is : op ∈ binaryBytes) : StackThrows op := by
  intro p H F lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post throwing around at_ bad done
  obtain ⟨place, -⟩ := binaryPlaces is
  have site := at_.site
  rw [target, place] at site
  have few := at_.few
  have bad : binary (binaryValue op.toNat) s = .error .invalidNumber := by
    by_cases other : op = 0x9d
    · subst other
      have meaning : Script.Interpreter.execute c data next (Opcode.ofByte 0x9d) s =
          (binary (binaryValue (0x9d : UInt8).toNat) s).bind
            (Script.Interpreter.verifyTop .numEqualVerify) := rfl
      rw [meaning] at bad
      cases eq : binary (binaryValue (0x9d : UInt8).toNat) s with
      | error e => rw [eq] at bad; exact bad
      | ok t =>
        rw [eq] at bad
        exact absurd bad (verify_other (by decide))
    · rwa [binaryMeaning is other] at bad
  unfold binary at bad
  rcases two_rows rows with one | ⟨front, lower, upper, rfl⟩
  · rw [← at_.items] at bad
    match rows, one with
    | [], _ => simp [stackItems] at bad
    | [_], _ => simp [stackItems] at bad
  have items : s.stack = upper.bytes :: lower.bytes :: stackItems front := by
    rw [← at_.items, stackItems_snoc, stackItems_snoc]
  rw [items] at bad
  simp only [List.length_append, List.length_singleton] at few
  refine binaryBad throwing around.services.helpers around.fixed at_.stage site (by omega) ?_ done
  rcases Spend.readNumber_cases lower.bytes with ⟨read, -⟩ | ⟨a, read, ok⟩
  · exact .inl read
  refine .inr ⟨⟨a, read⟩, ?_⟩
  rcases Spend.readNumber_cases upper.bytes with ⟨read, -⟩ | ⟨b, -, ok'⟩
  · exact read
  · simp only [ok, ok'] at bad
    contradiction

end BtcLean.Impl.ISA.X86.Interpreter
