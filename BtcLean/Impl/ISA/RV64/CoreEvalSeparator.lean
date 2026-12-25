import BtcLean.Impl.ISA.RV64.CoreEvalClosed
import BtcLean.Impl.ISA.RV64.CoreEvalSeparatorCode
import BtcLean.Impl.ISA.RV64.CoreEvalSize

/-!
  # OP_CODESEPARATOR on RV64

  OP_CODESEPARATOR moves the start of the code that signatures commit to. It
  also stores its index in the execution data. The loop reaches the handler
  by a jump of its own, so this module covers both that jump and the entry
  of the jump table.

  Checked claims:
  * `Between.separator`: from the count of the opcode on, the step has the
    result of the reference in both kinds of branches.
  * `separatorRuns`: the handler has the result of the reference.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (handle)
open BtcLean.Script (Context ExecState SpendContext)
open BtcLean.Secp256k1 (Point)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell table tx cache : Word} {E : EvalCall} {ctx : SpendContext}
  {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {mine : List (Word × Nat)} {k n next : Nat} {s : ExecState} {L : Layout} {r : Nat → Word}
  {post : State → Prop} {data : List UInt8}

/-- Consensus flags do not contain the policy against OP_CODESEPARATOR. -/
private theorem separatorPolicy (flags : Script.Flags) :
    X86.Eval.Consensus.argument flags >>> 16 &&& 1#64 = 0#64 := by
  cases flags
  decide +revert +kernel

/-- The handler stores the position after the opcode. -/
private theorem Between.separated (fixed : EvalFixed p H lib S base start cell E)
    (exec : EvalExec S E) (h : Between H S base start E mine k m s L)
    (cursor : E.cursor = E.data + word next) (inside : next ≤ E.code.length)
    (hold : EvalHold (E.during s L) r)
    (r13 : r 13 = L.altOut + word (24 * L.altRows.length)) (r14 : r 14 = L.altOut)
    (live : s.conditions.all id = true)
    (done : Handled p H lib post S base start E mine k (handle c 0xab data next s)) :
    Served p lib post ⟨evalEntry + 5192, r, m⟩ := by
  rw [handle, ite_eq_left live] at done
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
      readLE m (E.sp + o) i = w := h.stage.cells _ mem
  have execAt := cell 80#64 8 E.exec (by simp [EvalCall.cells, EvalCall.during])
  have cursorAt := cell 208#64 8 E.cursor (by simp [EvalCall.cells, EvalCall.during])
  have depth := cell 96#64 8 (E.during s L).depth (by simp [EvalCall.cells])
  have read := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have regs := hold.all
  have ratio := fixed.third.now h.stage.work
  have write := field_access (k := 40) (span_part fixed.ses.write exec.inside fixed.ses.gap)
    exec.even 36#64 4 (by decide) (by decide)
  obtain ⟨t, path, pcT, kept, r25, r26, r12, r20, same⟩ := separatorStore linked room regs.1
    regs.2.2.2.1 read fixed.vecEven h.stage.stack.first h.stage.stack.last
    (le_trans h.stage.stack.fits h.stage.stack.small) cursorAt execAt
    regs.2.2.2.2.2.2.2.2.1 write ratio fixed.third.read
  have keep : Changes (spots E.sp [(48#64, 8)] ++ [(E.exec + 36#64, 4)]) m t.mem := by
    rw [same]
    exact .trans (storeLE_changes.mono (by simp [spots])) (storeLE_changes.mono (by simp))
  have skip (o : Word) (i : Nat) (fit : (o + 65776#64).toNat + i ≤ 67520)
      (far : ∀ a ∈ [((48#64 : Word), 8)], SlotsApart a (o, i)) :
      readLE t.mem (E.sp + o) i = readLE m (E.sp + o) i := by
    refine keep.read (Clear.apart (r := (E.sp + o, i)) fun q mem => ?_)
    rcases List.mem_append.mp mem with mem | mem
    · exact spots_apart (zs := [(o, i)])
        (fun a mem z mem' => List.mem_singleton.mp mem' ▸ far a mem) q mem _ (by simp [spots])
    · rw [List.mem_singleton.mp mem]
      exact (exec.apart.symm.mono (Part.at_ (s := (E.exec, 40)) 36#64 4 (by simp))).mono_right
        (E.slot o i fit)
  have after : Between H S base start E mine k t.mem { s with
      codeSeparator := some (Script.CodeSeparator.executed next (UInt32.ofNat s.opcodePosition)
        (c.sigVersion = .tapscript)) } L := by
    refine h.frame fixed exec keep (by decide) (by decide) ?_ ?_
      ((skip _ _ (by decide) (by decide)).trans depth)
      ((skip _ _ (by decide) (by decide)).trans h.stage.count) rfl rfl inside
    · exact List.forall_mem_singleton.mpr (Part.at_ (s := (E.exec, 40)) 36#64 4 (by simp))
    · have gap : Apart (E.exec + 36#64, 4) (E.sp + 48#64, 8) :=
        (exec.apart.symm.mono (Part.at_ (s := (E.exec, 40)) 36#64 4 (by simp))).mono_right
          (E.slot 48#64 8 (by decide))
      rw [same, storeLE_changes.read (Clear.apart (r := (E.sp + 48#64, 8))
        (List.forall_mem_singleton.mpr gap)), X86.StackReads.eight, cursor]
      rfl
  exact .code path (done t L ⟨pcT, hold.keep kept⟩ (r25.trans r13) (r26.trans r14) r20 r12 after)

/-- From the count of the opcode on, both kinds of branches go on as the
reference says. -/
theorem Between.separator
    (around : EvalAround p H lib S base start cell E table tx cache ctx c encode pair)
    (exec : EvalExec S E) (h : Between H S base start E mine (k + n) m s L)
    (cursor : E.cursor = E.data + word next) (inside : next ≤ E.code.length)
    (open_ : s.conditions.length ≤ 10000)
    (hold : EvalHold (E.during s L) r) (code : r 11 = word (0xab : UInt8).toNat)
    (count : r 14 = word s.opCount) (few : s.opCount ≤ 201)
    (done : s.conditions.all id = true →
      Handled p H lib post S base start E mine k (handle c 0xab data next s))
    (skip : s.conditions.all id = false → Handled p H lib post S base start E mine k (.ok s)) :
    Served p lib post ⟨evalEntry + 734, r, m⟩ := by
  replace h := h.fewer
  have fixed := around.fixed
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
      readLE m (E.sp + o) i = w := h.stage.cells _ mem
  have flags := cell 56#64 8 E.flags (by simp [EvalCall.cells, EvalCall.during])
  have alt := cell 336#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during])
  have altEnd := cell 344#64 8 (L.altOut + word (24 * L.altRows.length))
    (by simp [EvalCall.cells, EvalCall.during])
  have regs := hold.all
  obtain ⟨⟨pc1, q, m1⟩, path, pcV, kept, r25, r26, r13, r14, same⟩ := separatorTest linked room
    regs.1 code count few regs.2.2.2.2.2.2.2.2.2.1 regs.2.2.2.2.2.2.1 flags
    (by rw [around.spend.flagsArg]; exact separatorPolicy _) alt altEnd
  dsimp only at pcV kept r25 r26 r13 r14 same
  subst same
  have hold1 := hold.keep kept
  rw [EvalCall.closed_test open_] at pcV
  refine .code path ?_
  cases live : s.conditions.all id with
  | true =>
    rw [live, ite_eq_left rfl] at pcV
    subst pcV
    exact h.separated fixed exec cursor inside hold1 r13 r14 live (done live)
  | false =>
    rw [live, ite_eq_right Bool.false_ne_true] at pcV
    subst pcV
    have read := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
    have ratio := fixed.third.now h.stage.work
    obtain ⟨t, more, pcT, kept', s25, s26, s12, s20, same⟩ := separatorSkipped linked
      hold1.all.2.2.2.1 read fixed.vecEven h.stage.stack.first h.stage.stack.last
      (le_trans h.stage.stack.fits h.stage.stack.small) ratio fixed.third.read
    exact .code more (skip live t L ⟨pcT, hold1.keep kept'⟩ (s25.trans r25) (s26.trans r26) s20 s12
      (same.symm ▸ h))

/-- OP_CODESEPARATOR has the result of the reference. -/
theorem separatorRuns : OpcodeRuns 0 0xab := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  have live : s.conditions.all id = true := at_.reached.resolve_right (by decide)
  have fixed := around.fixed
  have h := at_.between
  have linked := fixed.linked.work fixed.ses h.stage.work
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) i = w := h.stage.cells _ mem
  have alt := cell 336#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during])
  have altEnd := cell 344#64 8 (L.altOut + word (24 * L.altRows.length))
    (by simp [EvalCall.cells, EvalCall.during])
  have site := at_.site
  rw [show target 0xab = evalEntry + 5188 by decide] at site
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨⟨pc1, q, m1⟩, path, pcV, kept, r13, r14, same⟩ := separatorStart linked
    (fixed.frame.room fixed.ses) hold.all.1 alt altEnd
  dsimp only at pcV kept r13 r14 same
  subst pcV same
  exact .code path (h.separated fixed at_.exec at_.cursor at_.inside (hold.keep kept) r13 r14 live
    done)

end BtcLean.Impl.ISA.RV64.CoreEval
