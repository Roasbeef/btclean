import BtcLean.Impl.ISA.Spend.TapReadsNumber
import BtcLean.Impl.ISA.X86.InterpreterOpcodeThrows
import BtcLean.Impl.ISA.X86.InterpreterTapSigAddRuns

/-!
  # OP_CHECKSIGADD with a number that is too long on x86-64

  The handler reads the number before it checks the signature. So the
  exception leaves the signature budget as it is.

  Checked claims:
  * `tapSigAddThrow`: in a tapscript OP_CHECKSIGADD ends the script with the
    status 1 if the middle operand has more than four bytes.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Context SpendContext ScriptNum.read)
open BtcLean.Secp256k1 (Point)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs table tx cache : Word} {E : EvalCall} {ctx : SpendContext}
  {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {mine : List (Word × Nat)}

/-- The number of OP_CHECKSIGADD is too long. -/
theorem tapSigAddThrow (throwing : Throwing p H F lib S base)
    (around : EvalAround p H lib S base start fs E table tx cache ctx c encode pair)
    (tap : c.sigVersion = .tapscript) (plain : Spend.PlainChecker c.checker) :
    OpcodeThrows p H lib S base start fs E c mine 3 0xba := by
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
  have site : EvalSite fs E (evalEntry + 5483) u := at_.site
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
  have failing : Failing p H lib post S base u.mem fs ((E.during s ⟨old, room, last, out, cap,
      front ++ [sigRow] ++ [numRow] ++ [keyRow], altOut, altCap, altRows⟩).owning (stageBlocks old
        room out cap (front ++ [sigRow] ++ [numRow] ++ [keyRow]) []))
      (stackBlocks altOut altCap altRows ++ mine) k 1 := by
    intro v n' old' room' last' out' cap' rows' siteV r13 r15 r14 status stage
    exact done v _ (Layout.main ⟨old, room, last, out, cap, _, altOut, altCap, altRows⟩ old'
        room' last' out' cap' rows')
      (.inl ⟨siteV.move rfl rfl, r13⟩) r15 r14 status
      (between.resume (z := E.cursor) fixed exec rfl stage)
  have room' := fixed0.frame.room fixed0.ses (by decide)
  have cell (o : Word) (i : Nat) (w : Word)
      (mem : (o, i, w) ∈ ((E.during s ⟨old, room, last, out, cap, front ++ [sigRow] ++ [numRow] ++
        [keyRow], altOut, altCap, altRows⟩).owning (stageBlocks old room out cap
          (front ++ [sigRow] ++ [numRow] ++ [keyRow]) [])).cells) :
      readLE u.mem (E.sp + o) i = w := h0.cells _ mem
  have versionAt : readLE u.mem (E.sp + 168#64) 4 = 3#64 :=
    (cell 168#64 4 E.version (by simp [EvalCall.cells, EvalCall.during, EvalCall.owning])).trans
      tap3
  have size : (front ++ [sigRow] ++ [numRow] ++ [keyRow]).length = front.length + 3 := by simp
  have linked := fixed0.linked.work fixed0.ses h0.work
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, g, keep, call, -, from_, -, one, -, g5, g12⟩ := sigAddEnter
    (f := f) (fs := fsU) linked room' top frame versionAt
    (cell 160#64 8 E.vec (by simp [EvalCall.cells, EvalCall.during, EvalCall.owning]))
    (span_part fixed0.ses.read fixed0.inside (by decide : 24 < 2 ^ 47))
    h0.stack.first (size ▸ h0.stack.last) (by omega)
    (cell 67#64 1 0 (by simp [EvalCall.cells, EvalCall.during, EvalCall.owning]))
  have h0 := h0.changes fixed0 keep (by decide) (by decide)
  have h0 := h0.changes fixed0 (link_changes call) (by decide) (by decide)
  exact .code path (h0.numberThrow throwing around.services.helpers fixed0 (by decide) call
    (path.direction.trans df) (i := front.length + 1) (limit := 4) (by simp) from_ one
    (by simpa using bad) g5 (g12.trans script) failing)

end BtcLean.Impl.ISA.X86.Interpreter
