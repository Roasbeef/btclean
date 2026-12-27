import BtcLean.Impl.ISA.RV64.CoreEvalNumber
import BtcLean.Impl.ISA.RV64.CoreEvalTapSigAddRuns
import BtcLean.Impl.ISA.Spend.TapReadsNumber

/-!
  # OP_CHECKSIGADD with a number that is too long on RV64

  The handler reads the number before it checks the signature. So the
  exception leaves the signature budget as it is.

  Checked claims:
  * `tapSigAddThrow`: in a tapscript OP_CHECKSIGADD ends the script with the
    status 1 if the middle operand has more than four bytes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context SpendContext ScriptNum.read)
open BtcLean.Secp256k1 (Point)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell table tx cache : Word} {E : EvalCall} {ctx : SpendContext}
  {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {mine : List (Word × Nat)}

/-- The number of OP_CHECKSIGADD is too long. -/
theorem tapSigAddThrow (throwing : Throwing p H F lib S base)
    (around : EvalAround p H lib S base start cell E table tx cache ctx c encode pair)
    (tap : c.sigVersion = .tapscript) (plain : Spend.PlainChecker c.checker) :
    OpcodeThrows p H lib S base start E c mine 3 0xba := by
  intro k data next s L u post at_ bad done
  obtain ⟨old, room, last, out, cap, rows, altOut, altCap, altRows⟩ := L
  have live : s.conditions.all id = true :=
    at_.reached.resolve_right fun cond => absurd cond (by decide)
  have between := at_.between
  have items := between.items
  have handled : Spend.handle c 0xba data next s = Script.Interpreter.checkSigAdd c s := by
    rw [Spend.handle, ite_eq_left live]
    rfl
  rw [handled] at bad
  obtain ⟨key, num, sig, rest, stack, bad⟩ := Spend.checkSigAdd_long plain bad
  have fixed := around.fixed
  have exec := at_.exec
  have tap3 : E.version = 3#64 := by rw [around.versionArg, tap]; rfl
  have site := at_.site
  rw [show target 0xba = evalEntry + 2572 by decide] at site
  have few := at_.few
  dsimp only at few items
  rw [← items, stackItems_length] at few
  -- the three operands
  obtain ⟨front, sigRow, numRow, keyRow, rfl⟩ :
      ∃ front a b c, rows = front ++ [a] ++ [b] ++ [c] := by
    rcases three_rows rows with short | shape
    · have size := congrArg List.length (items.trans stack)
      simp only [stackItems_length, List.length_cons] at size
      omega
    · exact shape
  rw [stackItems_snoc, stackItems_snoc, stackItems_snoc, stack] at items
  simp only [List.cons.injEq] at items
  rw [← items.2.1] at bad
  simp only [List.length_append, List.length_singleton] at few
  -- the handler starts with a new list of changes
  have h0 := between.stage.restart
  have fixed0 := between.stage.fixed fixed.during
  have room' := fixed0.frame.room fixed0.ses
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed0.ses.read fixed0.inside ⟨_, fixed0.ses.last⟩
  have size : (front ++ [sigRow] ++ [numRow] ++ [keyRow]).length = front.length + 3 := by simp
  have ended : readLE u.mem (E.vec + 8#64) 8 = out + word (24 * (front.length + 3)) := by
    rw [← size]
    exact h0.stack.last
  obtain ⟨t, path, pcT, memT, holdT, -, linkT, -, x11, -, x13, -⟩ := sigAddEnter
    (fixed0.linked.work fixed0.ses h0.work) room' site.hold tap3 readVec fixed.vecEven
    h0.stack.first ended rfl (by omega) (fixed0.third.now h0.work) fixed0.third.read
    (h0.cells (104#64, 8, 0) (by simp [EvalCall.cells]))
  rw [← site.pc] at path
  refine .code path ?_
  obtain ⟨pcU, rT, mT⟩ := t
  dsimp only at *
  subst memT
  have from_ : rT 11 = out + word (24 * (front.length + 1)) := by
    rw [x11, BitVec.add_assoc, show word (24 * front.length) + word 24 =
      word (24 * front.length + 24) from X86.Counts.add _ 24, Nat.mul_succ]
  refine h0.numberThrow throwing around.services.helpers fixed0
    (by decide) pcT linkT (i := front.length + 1) (limit := 4) (by simp) from_ x13 holdT
    (by simpa using bad) ?_
  intro v r n' old' room' last' out' cap' rows' hold failed status stage
  exact done v r { s with stack := stackItems rows', opCount := n' }
    (Layout.main ⟨old, room, last, out, cap, _, altOut, altCap, altRows⟩ old' room' last' out' cap'
      rows') hold (FailedAt.exit failed) status
    (between.resume (z := E.cursor) fixed exec rfl stage)

end BtcLean.Impl.ISA.RV64.CoreEval
