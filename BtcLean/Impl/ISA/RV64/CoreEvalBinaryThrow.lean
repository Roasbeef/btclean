import BtcLean.Impl.ISA.RV64.CoreEvalBinary
import BtcLean.Impl.ISA.RV64.CoreEvalThrows
import BtcLean.Impl.ISA.Spend.NumberCases

/-!
  # A binary opcode with a number that is too long on RV64

  Core reads the lower operand first, as the reference does.

  Checked claims:
  * `binaryThrows`: the thirteen binary arithmetic opcodes end the script
    with the status 1 if one operand has more than four bytes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Script (Context ExecState Opcode ScriptNum.read)
open BtcLean.Script.Interpreter (binary readNumber)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {u : State} {post : State → Prop}
  {front : List StackRow} {lower upper : StackRow}

/-- Two operands of which one is too long. -/
private theorem binaryBad (throwing : Throwing p H F lib S base) (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 3) u.mem n old room last out cap
      (front ++ [lower] ++ [upper]) [])
    (site : EvalSite E (evalEntry + 1460) u) (few : front.length ≤ 3999998)
    (bad : ScriptNum.read false 4 lower.bytes = none ∨
      (∃ a, ScriptNum.read false 4 lower.bytes = some a) ∧
        ScriptNum.read false 4 upper.bytes = none)
    (done : Failing p H lib post S base start E mine k 1) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses
  have readVec := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have size : (front ++ [lower] ++ [upper]).length = front.length + 2 := by simp
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨t, path, pc, link, to_, from_, minimal, largest, kept, ratio, same⟩ := binaryEnter
    (fixed.linked.work fixed.ses h.work) room' hold.all.1 hold.all.2.2.2.1 readVec fixed.vecEven
    h.stack.first (size ▸ h.stack.last) (by omega) (h.cells (104#64, 8, 0)
      (by simp [EvalCall.cells])) (fixed.third.now h.work) fixed.third.read
  rw [← same] at h
  refine .code path ?_
  rcases bad with bad | ⟨⟨a, good⟩, bad⟩
  · exact h.numberThrow throwing helpers fixed (by decide) pc link (i := front.length)
      (limit := 4) (by simp) from_ largest (hold.keep kept) (by simpa using bad) done
  refine h.numberCall (vals := [(20, third)]) helpers fixed pc link
    (by decide) (by decide) (by decide) (by decide) to_ (i := front.length) (limit := 4) (v := a)
    (by simp) from_ minimal largest (by decide) (hold.keep kept) (by simpa [Regs] using ratio)
    (by decide) (by simpa using good) fun w pc hold _ _ _ h => ?_
  clear to_ from_ minimal largest link path ratio kept
  -- the upper operand
  obtain ⟨pcW, r, m⟩ := w
  dsimp only at *
  subst pc
  obtain ⟨-, ended, fewer, -, -, -⟩ := h.top fixed
  obtain ⟨t, path, pc, link, -, from_, -, largest, kept, same⟩ := binaryNext
    (fixed.linked.work fixed.ses h.work) room' hold.all.1 hold.all.2.2.2.1 readVec fixed.vecEven
    h.stack.first ended rfl fewer (h.cells (104#64, 8, 0) (by simp [EvalCall.cells]))
  rw [← same] at h
  exact .code path (h.numberThrow throwing helpers fixed (by decide) pc link
    (i := (front ++ [lower]).length) (limit := 4) (by simp) from_ largest
    (hold.keep fun j mem => kept j (List.mem_append_left _ mem)) (by simpa using bad) done)

/-- The check of the top never reports a number. -/
private theorem verify_other {t : ExecState} {e : Script.ScriptError} (h : e ≠ .invalidNumber) :
    Script.Interpreter.verifyTop e t ≠ .error .invalidNumber := by
  unfold Script.Interpreter.verifyTop
  split
  · simp
  · split <;> simp [h]

/-- One operand of a binary opcode is too long. -/
theorem binaryThrows {op : UInt8} (is : op ∈ binaryBytes) : StackThrows op := by
  intro p H F lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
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

end BtcLean.Impl.ISA.RV64.CoreEval
