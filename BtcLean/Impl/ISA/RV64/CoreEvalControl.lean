import BtcLean.Impl.ISA.Core.ExecUpdate
import BtcLean.Impl.ISA.RV64.CoreEvalBranch
import BtcLean.Impl.ISA.RV64.CoreEvalControlCode
import BtcLean.Impl.ISA.RV64.CoreEvalElseCode
import BtcLean.Impl.ISA.RV64.CoreEvalOpcode
import BtcLean.Impl.ISA.RV64.CoreEvalSize
import BtcLean.Impl.ISA.RV64.CoreEvalStackOpcode

/-!
  # The opcodes for control flow without an operand on RV64

  None of these opcodes reads an element of the stack. Some change a local
  variable of the loop, some do nothing, and some always fail.

  Checked claims:
  * OP_ELSE, OP_ENDIF, OP_NOP, the upgradable NOPs and OP_RETURN have the
    result of the reference.
  * So has every opcode without a meaning, and OP_VERIF and OP_VERNOTIF.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (handle)
open BtcLean.Script (ConditionStack Context ExecState Opcode ScriptError CheckContext)
open BtcLean.Secp256k1 (Point)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell : Word} {E : EvalCall} {mine : List (Word × Nat)} {k : Nat}
  {op : UInt8} {data : List UInt8} {next n : Nat} {s : ExecState} {L : Layout} {u : State}
  {post : State → Prop} {e : ScriptError}

/-- A handler that only fails agrees with an error of the reference. -/
theorem AtHandler.fails (fixed : EvalFixed p H lib S base start cell E)
    (at_ : AtHandler H S base start E mine (k + (0 + wide L.rows.length)) op data next s L u)
    (here : handlerPlace op.toNat = n)
    (code : Fails p n (Spend.statusCode e).toNat u.mem E.sp)
    (done : Handled p H lib post S base start E mine k (.error e)) : Served p lib post u := by
  have h := at_.between
  have cell (o : Word) (w : Word) (mem : (o, 8, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) 8 = w := h.stage.cells _ mem
  have site := at_.site
  rw [target, here] at site
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  have regs := hold.all
  have write : DataAccess p.writable E.err 4 := err_write fixed
  obtain ⟨v, path, failed⟩ := code regs.1 regs.2.2.2.2.2.1
    (cell 336#64 L.altOut (by simp [EvalCall.cells, EvalCall.during]))
    (cell 344#64 (L.altOut + word (24 * L.altRows.length))
      (by simp [EvalCall.cells, EvalCall.during])) fixed.errSome write
  exact .code path (Between.failed fixed at_.exec h done hold failed)

/-- Every byte without a meaning leads to the same place, and so does every
upgradable NOP. -/
private theorem places : ∀ n < 256,
    (Opcode.ofByte (.ofNat n) = .invalid ∨ Opcode.ofByte (.ofNat n) = .verIf →
      handlerPlace n = 840) ∧
    (Opcode.ofByte (.ofNat n) = .upgradableNop → handlerPlace n = 1520) := by
  decide +kernel

private theorem place (op : UInt8) :
    (Opcode.ofByte op = .invalid ∨ Opcode.ofByte op = .verIf → handlerPlace op.toNat = 840) ∧
      (Opcode.ofByte op = .upgradableNop → handlerPlace op.toNat = 1520) := by
  simpa using places op.toNat op.toNat_lt

/-- An opcode without a meaning fails. -/
theorem invalidRuns (none : Opcode.ofByte op = .invalid) : OpcodeRuns 0 op := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  have live : s.conditions.all id = true :=
    at_.reached.resolve_right (by rw [none]; exact Bool.false_ne_true)
  rw [handle, ite_eq_left live, none] at done
  have fixed := around.fixed
  exact at_.fails (e := .badOpcode) fixed ((place op).1 (.inl none))
    (invalidFailed (fixed.linked.work fixed.ses at_.between.stage.work)
      (fixed.frame.room fixed.ses)) done

/-- OP_VERIF and OP_VERNOTIF fail in every branch. -/
theorem verIfRuns (none : Opcode.ofByte op = .verIf) : OpcodeRuns 0 op := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  have bad : handle c op data next s = .error .badOpcode := by
    rw [handle, none]
    split <;> rfl
  rw [bad] at done
  have fixed := around.fixed
  exact at_.fails (e := .badOpcode) fixed ((place op).1 (.inr none))
    (invalidFailed (fixed.linked.work fixed.ses at_.between.stage.work)
      (fixed.frame.room fixed.ses)) done

/-- OP_RETURN fails. -/
theorem returnRuns : OpcodeRuns 0 0x6a := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  have live : s.conditions.all id = true := at_.reached.resolve_right (by decide)
  rw [handle, ite_eq_left live] at done
  have fixed := around.fixed
  exact at_.fails (e := .opReturn) fixed (by decide)
    (returnFailed (fixed.linked.work fixed.ses at_.between.stage.work)
      (fixed.frame.room fixed.ses)) done

/-- OP_NOP does nothing. -/
theorem nopRuns : OpcodeRuns 0 0x61 := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  have live : s.conditions.all id = true := at_.reached.resolve_right (by decide)
  rw [handle, ite_eq_left live] at done
  exact Handled.going around.fixed at_.between.fewer at_.site done

/-- The policy against upgradable NOPs is off for consensus flags. -/
private theorem consensus (flags : Script.Flags) :
    X86.Eval.Consensus.argument flags &&& 128#64 = 0#64 := by
  cases flags
  decide +revert +kernel

/-- An upgradable NOP does nothing. -/
theorem upgradableNopRuns (none : Opcode.ofByte op = .upgradableNop) : OpcodeRuns 0 op := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  have live : s.conditions.all id = true :=
    at_.reached.resolve_right (by rw [none]; exact Bool.false_ne_true)
  rw [handle, ite_eq_left live, none] at done
  have fixed := around.fixed
  have h := at_.between.fewer
  have linked := fixed.linked.work fixed.ses h.stage.work
  have cell (o : Word) (w : Word) (mem : (o, 8, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) 8 = w := h.stage.cells _ mem
  have flags := cell 56#64 E.flags (by simp [EvalCall.cells, EvalCall.during])
  have alt := cell 336#64 L.altOut (by simp [EvalCall.cells, EvalCall.during])
  have altEnd := cell 344#64 (L.altOut + word (24 * L.altRows.length))
    (by simp [EvalCall.cells, EvalCall.during])
  have read := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have ratio := fixed.third.now h.stage.work
  have site := at_.site
  rw [target, (place op).2 none] at site
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  have regs := hold.all
  obtain ⟨t, path, pcT, kept, r25, r26, r12, r20, same⟩ := nopNext linked
    (fixed.frame.room fixed.ses) regs.1 regs.2.2.2.1 read fixed.vecEven h.stage.stack.first
    h.stage.stack.last (le_trans h.stage.stack.fits h.stage.stack.small) flags
    (by rw [around.flagsArg]; exact consensus _) alt altEnd ratio fixed.third.read
  exact .code path (done t L ⟨pcT, hold.keep kept⟩ r25 r26 r20 r12 (same.symm ▸ h))

/-- The result for OP_ELSE does not depend on the branch. -/
private theorem else_eq {c : Context} {s : ExecState} {data : List UInt8} {next : Nat} :
    handle c 0x67 data next s = match s.conditions with
      | [] => .error .unbalancedConditional
      | b :: bs => .ok { s with conditions := (!b) :: bs } := by
  rw [handle]
  split <;> rfl

/-- The result for OP_ENDIF does not depend on the branch. -/
private theorem endIf_eq {c : Context} {s : ExecState} {data : List UInt8} {next : Nat} :
    handle c 0x68 data next s = match s.conditions with
      | [] => .error .unbalancedConditional
      | _ :: bs => .ok { s with conditions := bs } := by
  rw [handle]
  split <;> rfl

/-- OP_ELSE changes the innermost conditional. -/
theorem elseRuns : OpcodeRuns 0 0x67 := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  rw [else_eq] at done
  have fixed := around.fixed
  have h := at_.between.fewer
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses
  have cell (o : Word) (w : Word) (mem : (o, 8, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) 8 = w := h.stage.cells _ mem
  have depth := cell 96#64 (E.during s L).depth (by simp [EvalCall.cells])
  change readLE u.mem _ 8 = word (ConditionStack.ofList s.conditions).size at depth
  cases bits : s.conditions with
  | nil =>
    rw [bits] at done depth
    exact at_.fails (e := .unbalancedConditional) fixed (by decide) (elseEmpty linked room depth)
      done
  | cons b bs =>
    rw [bits] at done depth
    have read := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
    have few : bs.length + 1 ≤ 4000000 := by
      have := at_.open_; have := at_.position; have := at_.inside; have := fixed.fits
      rw [bits, List.length_cons] at *
      omega
    have alt := cell 336#64 L.altOut (by simp [EvalCall.cells, EvalCall.during])
    have altEnd := cell 344#64 (L.altOut + word (24 * L.altRows.length))
      (by simp [EvalCall.cells, EvalCall.during])
    have ratio := fixed.third.now h.stage.work
    have site := at_.site
    rw [show target 0x67 = evalEntry + 2516 by decide] at site
    obtain ⟨pc, r, m⟩ := u
    obtain ⟨pcE, hold⟩ := site
    dsimp only at *
    subst pcE
    have regs := hold.all
    have closed : r 24 = closedWord (.ofList s.conditions) := regs.2.2.2.2.2.2.2.2.2.1
    rw [bits] at closed
    obtain ⟨t, path, pcT, kept, r24, r25, r26, r12, r20, same⟩ := elseOpen linked room regs.1
      regs.2.2.2.1 read fixed.vecEven h.stage.stack.first h.stage.stack.last
      (le_trans h.stage.stack.fits h.stage.stack.small) alt altEnd ratio fixed.third.read depth
      rfl (by omega) closed (firstFalse_le rfl)
    rw [ConditionStack.toggleTop_ofList_cons] at r24
    exact .code path (done t L ⟨pcT, hold.branch kept r24⟩ r25 r26 r20 r12
      (same.symm ▸ h.branch fixed at_.exec .refl depth))

/-- OP_ENDIF closes the innermost conditional. -/
theorem endIfRuns : OpcodeRuns 0 0x68 := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  rw [endIf_eq] at done
  have fixed := around.fixed
  have h := at_.between.fewer
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses
  have cell (o : Word) (w : Word) (mem : (o, 8, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) 8 = w := h.stage.cells _ mem
  have depth := cell 96#64 (E.during s L).depth (by simp [EvalCall.cells])
  change readLE u.mem _ 8 = word (ConditionStack.ofList s.conditions).size at depth
  cases bits : s.conditions with
  | nil =>
    rw [bits] at done depth
    exact at_.fails (e := .unbalancedConditional) fixed (by decide) (endEmpty linked room depth)
      done
  | cons b bs =>
    rw [bits] at done depth
    have read := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
    have few : bs.length + 1 ≤ 4000000 := by
      have := at_.open_; have := at_.position; have := at_.inside; have := fixed.fits
      rw [bits, List.length_cons] at *
      omega
    have alt := cell 336#64 L.altOut (by simp [EvalCall.cells, EvalCall.during])
    have altEnd := cell 344#64 (L.altOut + word (24 * L.altRows.length))
      (by simp [EvalCall.cells, EvalCall.during])
    have ratio := fixed.third.now h.stage.work
    have site := at_.site
    rw [show target 0x68 = evalEntry + 4416 by decide] at site
    obtain ⟨pc, r, m⟩ := u
    obtain ⟨pcE, hold⟩ := site
    dsimp only at *
    subst pcE
    have regs := hold.all
    have closed : r 24 = closedWord (.ofList s.conditions) := regs.2.2.2.2.2.2.2.2.2.1
    rw [bits] at closed
    obtain ⟨t, path, pcT, kept, r24, r25, r26, r12, r20, same⟩ := endOpen linked room regs.1
      regs.2.2.2.1 read fixed.vecEven h.stage.stack.first h.stage.stack.last
      (le_trans h.stage.stack.fits h.stage.stack.small) alt altEnd ratio fixed.third.read depth
      rfl (by omega) closed (firstFalse_le rfl)
    rw [ConditionStack.popBack_ofList_cons] at r24 same
    refine .code path (done t L ⟨pcT, hold.branch kept r24⟩ r25 r26 r20 r12
      (h.branch fixed at_.exec ?_ ?_))
    · rw [same]
      exact storeLE_changes.mono (by simp [spots])
    · rw [same, X86.StackReads.eight]

end BtcLean.Impl.ISA.RV64.CoreEval
