import BtcLean.Impl.ISA.Core.ExecUpdate
import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.X86.InterpreterBranch
import BtcLean.Impl.ISA.X86.InterpreterElseCode
import BtcLean.Impl.ISA.X86.InterpreterEndIfCode
import BtcLean.Impl.ISA.X86.InterpreterOpcode
import BtcLean.Impl.ISA.X86.InterpreterSeparatorCode
import BtcLean.Impl.ISA.X86.InterpreterSize
import BtcLean.Impl.ISA.X86.InterpreterStatusCode

/-!
  # The opcodes for control flow without an operand on x86-64

  None of these opcodes reads an element of the stack. Some change a local
  variable of the loop, some do nothing, and some always fail.

  Checked claims:
  * OP_ELSE, OP_ENDIF, OP_CODESEPARATOR, OP_NOP, the upgradable NOPs and
    OP_RETURN have the result of the reference.
  * So has every opcode without a meaning, and OP_VERIF and OP_VERNOTIF.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (handle separatorByte)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ConditionStack Context ExecState Opcode ScriptError CheckContext)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

set_option maxRecDepth 65536

section

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs : Word} {E : EvalCall} {mine : List (Word × Nat)} {k : Nat}
  {op : UInt8} {data : List UInt8} {next place : Nat} {s : ExecState} {L : Layout} {u : State}
  {post : State → Prop} {e : ScriptError}

/-- The machine code from the offset `place` stores the status `status` and
goes to the common exit. -/
def Fails (p : Permissions) (place status : Nat) (m : Memory) (sp : Word) : Prop :=
  ∀ {fs err altHi altLo : Word} {r : Nat → Word} {f : Flags}, Linked p m →
    StackRoom p 65760 1856 0 sp → r 4 = sp → r 5 = sp + 1840#64 →
    readLE m (sp + 152#64) 8 = err → readLE m (sp + 320#64) 8 = altLo →
    readLE m (sp + 328#64) 8 = altHi → err ≠ 0 → UserSpan p.writable err 4 →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 place, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err (word status)))

/-- A handler that only fails agrees with an error of the reference. -/
theorem AtHandler.fails (fixed : EvalFixed p H lib S base start fs E)
    (at_ : AtHandler H S base start fs E mine (k + (0 + wide L.rows.length)) op data next s L u)
    (here : handlerPlace op.toNat = place)
    (code : Fails p place (Spend.statusCode e).toNat u.mem E.sp)
    (done : Handled p H lib post S base start fs E mine k (.error e)) : Served p lib post u := by
  have h := at_.between
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses (by decide)
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) i = w := h.stage.cells _ mem
  have site := at_.site
  rw [target, here] at site
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, v, path, failed⟩ := code (fs := fsV) (f := f) linked room top frame
    (cell 152#64 8 E.err (by simp [EvalCall.cells, EvalCall.during]))
    (cell 320#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during]))
    (cell 328#64 8 (L.altOut + word (24 * L.altRows.length))
      (by simp [EvalCall.cells, EvalCall.during])) fixed.errSome (err_write fixed)
  exact .code path (Between.failed fixed at_.exec h done (script ▸ failed)
    (path.direction.trans df))

end

/-- Every byte without a meaning leads to the same place, and so does every
upgradable NOP. -/
private theorem places : ∀ n < 256,
    (Opcode.ofByte (.ofNat n) = .invalid ∨ Opcode.ofByte (.ofNat n) = .verIf →
      handlerPlace n = 1269) ∧
    (Opcode.ofByte (.ofNat n) = .upgradableNop → handlerPlace n = 2393) := by
  decide +kernel

private theorem place (op : UInt8) :
    (Opcode.ofByte op = .invalid ∨ Opcode.ofByte op = .verIf → handlerPlace op.toNat = 1269) ∧
      (Opcode.ofByte op = .upgradableNop → handlerPlace op.toNat = 2393) := by
  simpa using places op.toNat op.toNat_lt

/-- An opcode without a meaning fails. -/
theorem invalidRuns (none : Opcode.ofByte op = .invalid) : OpcodeRuns 0 op := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  have live : s.conditions.all id = true :=
    at_.reached.resolve_right (by rw [none]; exact Bool.false_ne_true)
  rw [handle, ite_eq_left live, none] at done
  exact at_.fails (e := .badOpcode) around.fixed ((place op).1 (.inl none))
    (fun linked room top frame errAt first last some write =>
      invalidFailed linked room top frame errAt first last some write) done

/-- OP_VERIF and OP_VERNOTIF fail in every branch. -/
theorem verIfRuns (none : Opcode.ofByte op = .verIf) : OpcodeRuns 0 op := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  have bad : handle c op data next s = .error .badOpcode := by
    rw [handle, none]
    split <;> rfl
  rw [bad] at done
  exact at_.fails (e := .badOpcode) around.fixed ((place op).1 (.inr none))
    (fun linked room top frame errAt first last some write =>
      invalidFailed linked room top frame errAt first last some write) done

/-- OP_RETURN fails. -/
theorem returnRuns : OpcodeRuns 0 0x6a := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  have live : s.conditions.all id = true := at_.reached.resolve_right (by decide)
  rw [handle, ite_eq_left live] at done
  exact at_.fails (e := .opReturn) around.fixed (by decide)
    (fun linked room top frame errAt first last some write =>
      returnFailed linked room top frame errAt first last some write) done

/-- OP_NOP does nothing. -/
theorem nopRuns : OpcodeRuns 0 0x61 := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  have live : s.conditions.all id = true := at_.reached.resolve_right (by decide)
  rw [handle, ite_eq_left live] at done
  exact Handled.going around.fixed at_.between.fewer at_.site done

/-- The policy against upgradable NOPs is off for consensus flags. -/
private theorem consensus (flags : Script.Flags) :
    BitVec.truncate 8 (Eval.Consensus.argument flags) &&& 128#8 = 0#8 := by
  cases flags
  decide +revert +kernel

/-- So is the policy against OP_CODESEPARATOR. -/
private theorem separatorPolicy (flags : Script.Flags) :
    Eval.Consensus.argument flags &&& 65536#64 = 0#64 := by
  cases flags
  decide +revert +kernel

/-- The first byte of a stored word. -/
private theorem firstByte (m : Memory) (a : Word) :
    BitVec.truncate 8 (readLE m a 1) = BitVec.truncate 8 (readLE m a 4) := by
  have one := readLE_byte m a (w := 1) (i := 0) (by decide) (by decide)
  have four := readLE_byte m a (w := 4) (i := 0) (by decide) (by decide)
  simpa using one.trans four.symm

/-- An upgradable NOP does nothing. -/
theorem upgradableNopRuns (none : Opcode.ofByte op = .upgradableNop) : OpcodeRuns 0 op := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  have live : s.conditions.all id = true :=
    at_.reached.resolve_right (by rw [none]; exact Bool.false_ne_true)
  rw [handle, ite_eq_left live, none] at done
  have fixed := around.fixed
  have h := at_.between.fewer
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses (by decide)
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) i = w := h.stage.cells _ mem
  have flags := cell 104#64 4 E.flags (by simp [EvalCall.cells, EvalCall.during])
  have alt := cell 320#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during])
  have altEnd := cell 328#64 8 (L.altOut + word (24 * L.altRows.length))
    (by simp [EvalCall.cells, EvalCall.during])
  have off : BitVec.truncate 8 (readLE u.mem (E.sp + 104#64) 1) &&& 128#8 = 0#8 := by
    rw [firstByte, flags, around.flagsArg]
    exact consensus _
  have site := at_.site
  rw [target, (place op).2 none] at site
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, v, path, pcV, tlsV, topV, frameV, scriptV, r13, r15, same⟩ := nopNext (f := f)
    (fs := fsV) linked room top frame off alt altEnd
  exact .code path (Handled.loaded fixed (same.symm ▸ h) ⟨pcV, topV, frameV,
    scriptV.trans script, tlsV, path.direction.trans df⟩ r13 r15 done)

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
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  rw [else_eq] at done
  have fixed := around.fixed
  have h := at_.between.fewer
  cases bits : s.conditions with
  | nil =>
    rw [bits] at done
    refine at_.fails (e := .unbalancedConditional) fixed (by decide)
      (fun linked room top frame errAt first last some write =>
        elseEmpty linked room top frame errAt first last some write ?_) done
    refine (h.stage.cells (96#64, 4, (E.during s L).depth) (by simp [EvalCall.cells])).trans ?_
    rw [EvalCall.depth, EvalCall.during, bits]
    rfl
  | cons b bs =>
    rw [bits] at done
    have linked := fixed.linked.work fixed.ses h.stage.work
    have room := fixed.frame.room fixed.ses (by decide)
    have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
        readLE u.mem (E.sp + o) i = w := h.stage.cells _ mem
    have read : UserSpan p.readable E.vec 24 :=
      span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
    have few : bs.length + 1 ≤ 4000000 := by
      have := at_.open_; have := at_.position; have := at_.inside; have := fixed.fits
      rw [bits, List.length_cons] at *
      omega
    have depth := cell 96#64 4 (E.during s L).depth (by simp [EvalCall.cells])
    have closed := cell 112#64 4 (E.during s L).closed (by simp [EvalCall.cells])
    have alt := cell 320#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during])
    have altEnd := cell 328#64 8 (L.altOut + word (24 * L.altRows.length))
      (by simp [EvalCall.cells, EvalCall.during])
    have vecAt := cell 160#64 8 E.vec (by simp [EvalCall.cells, EvalCall.during])
    change readLE u.mem _ 4 = word (ConditionStack.ofList s.conditions).size at depth
    change readLE u.mem _ 4 = closedWord (.ofList s.conditions) at closed
    rw [bits] at depth closed
    have site := at_.site
    rw [show target 0x67 = evalEntry + 7294 by decide] at site
    obtain ⟨pc, r, f, m, fsV⟩ := u
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site
    dsimp only at *
    subst pcE tls
    obtain ⟨-, v, path, pcV, tlsV, topV, frameV, scriptV, r13, r15, r2, same⟩ := elseOpen (f := f)
      (fs := fsV) linked room top frame vecAt read h.stage.stack.first h.stage.stack.last
      (le_trans h.stage.stack.fits h.stage.stack.small) alt altEnd depth rfl (by omega) closed
      (firstFalse_le rfl)
    rw [ConditionStack.toggleTop_ofList_cons] at same
    refine .code path (done v L ⟨pcV, topV, frameV, scriptV.trans script, tlsV,
      path.direction.trans df⟩ r13 r15 r2 (h.branch fixed at_.exec ?_ ?_ ?_))
    · rw [same]
      spot_changes
    · rw [same]
      stack_reads
      exact depth
    · rw [same, StackReads.four]
      exact closedWord_low (by simpa using few)

/-- OP_ENDIF closes the innermost conditional. -/
theorem endIfRuns : OpcodeRuns 0 0x68 := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  rw [endIf_eq] at done
  have fixed := around.fixed
  have h := at_.between.fewer
  cases bits : s.conditions with
  | nil =>
    rw [bits] at done
    refine at_.fails (e := .unbalancedConditional) fixed (by decide)
      (fun linked room top frame errAt first last some write =>
        endEmpty linked room top frame errAt first last some write ?_) done
    refine (h.stage.cells (96#64, 4, (E.during s L).depth) (by simp [EvalCall.cells])).trans ?_
    rw [EvalCall.depth, EvalCall.during, bits]
    rfl
  | cons b bs =>
    rw [bits] at done
    have linked := fixed.linked.work fixed.ses h.stage.work
    have room := fixed.frame.room fixed.ses (by decide)
    have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
        readLE u.mem (E.sp + o) i = w := h.stage.cells _ mem
    have read : UserSpan p.readable E.vec 24 :=
      span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
    have few : bs.length + 1 ≤ 4000000 := by
      have := at_.open_; have := at_.position; have := at_.inside; have := fixed.fits
      rw [bits, List.length_cons] at *
      omega
    have depth := cell 96#64 4 (E.during s L).depth (by simp [EvalCall.cells])
    have closed := cell 112#64 4 (E.during s L).closed (by simp [EvalCall.cells])
    have alt := cell 320#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during])
    have altEnd := cell 328#64 8 (L.altOut + word (24 * L.altRows.length))
      (by simp [EvalCall.cells, EvalCall.during])
    have vecAt := cell 160#64 8 E.vec (by simp [EvalCall.cells, EvalCall.during])
    change readLE u.mem _ 4 = word (ConditionStack.ofList s.conditions).size at depth
    change readLE u.mem _ 4 = closedWord (.ofList s.conditions) at closed
    rw [bits] at depth closed
    have site := at_.site
    rw [show target 0x68 = evalEntry + 7103 by decide] at site
    obtain ⟨pc, r, f, m, fsV⟩ := u
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site
    dsimp only at *
    subst pcE tls
    have away : ∀ o ∈ [(0 : Nat), 8], ∀ w, readLE (storeLE 4 m (E.sp + 96#64) w)
        (E.vec + BitVec.ofNat 64 o) 8 = readLE m (E.vec + BitVec.ofNat 64 o) 8 := by
      intro o mem w
      have part : Part (E.vec + BitVec.ofNat 64 o, 8) (E.vec, 24) := by
        rcases List.mem_pair.mp mem with rfl | rfl <;>
          exact Part.at_ (s := (E.vec, 24)) _ _ (by simp)
      exact storeLE_changes.read (Clear.apart (r := (E.vec + BitVec.ofNat 64 o, 8))
        (List.forall_mem_singleton.mpr
          ((fixed.apart.mono (E.slot (96#64) 4 (by decide))).mono_right part)))
    obtain ⟨-, v, path, pcV, tlsV, topV, frameV, scriptV, r13, r15, r2, same⟩ := endOpen (f := f)
      (fs := fsV) linked room top frame vecAt read h.stage.stack.first h.stage.stack.last
      (le_trans h.stage.stack.fits h.stage.stack.small) away alt altEnd depth rfl (by omega) closed
      (firstFalse_le rfl)
    rw [ConditionStack.popBack_ofList_cons] at same
    refine .code path (done v L ⟨pcV, topV, frameV, scriptV.trans script, tlsV,
      path.direction.trans df⟩ r13 r15 r2 (h.branch fixed at_.exec ?_ ?_ ?_))
    · rw [same]
      spot_changes
    · rw [same]
      stack_reads
      exact Counts.low (n := bs.length) (by omega)
    · rw [same, StackReads.four]
      exact closedWord_low (by omega)

/-- OP_CODESEPARATOR moves the start of the code that signatures cover. -/
theorem separatorRuns : OpcodeRuns 0 0xab := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  have live : s.conditions.all id = true := at_.reached.resolve_right (by decide)
  rw [handle, ite_eq_left live] at done
  have fixed := around.fixed
  have exec := at_.exec
  have h := at_.between.fewer
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses (by decide)
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) i = w := h.stage.cells _ mem
  have flags := cell 104#64 4 E.flags (by simp [EvalCall.cells, EvalCall.during])
  have depth := cell 96#64 4 (E.during s L).depth (by simp [EvalCall.cells])
  have closed := cell 112#64 4 (E.during s L).closed (by simp [EvalCall.cells])
  have position := cell 108#64 4 (word s.opcodePosition) (by simp [EvalCall.cells,
    EvalCall.during])
  have execAt := cell 80#64 8 E.exec (by simp [EvalCall.cells, EvalCall.during])
  have cursor := cell 184#64 8 E.cursor (by simp [EvalCall.cells, EvalCall.during])
  have alt := cell 320#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during])
  have altEnd := cell 328#64 8 (L.altOut + word (24 * L.altRows.length))
    (by simp [EvalCall.cells, EvalCall.during])
  have small : s.opcodePosition < 2 ^ 32 := by
    have := at_.position; have := at_.inside; have := fixed.fits
    omega
  have write : UserSpan p.writable (E.exec + 36#64) 4 :=
    (span_part fixed.ses.write ((Part.head E.execSize_ge).trans exec.inside)
      (by decide : 40 < 2 ^ 47)).field 36 4 (by simp)
  have off : readLE u.mem (E.sp + 104#64) 4 &&& 65536#64 = 0#64 := by
    rw [flags, around.flagsArg]
    exact separatorPolicy _
  have none : (E.during s L).closed = 4294967295#64 := EvalCall.during_closed live
  have site := at_.site
  rw [show target 0xab = evalEntry + 1136 by decide] at site
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, v, path, pcV, tlsV, keptV, r0, r2, -, -, same⟩ := separatorStart (f := f)
    (fs := fsV) linked room frame off alt altEnd
  obtain ⟨pc1, q, g, m1, fs1⟩ := v
  dsimp only at *
  subst pcV tlsV same
  obtain ⟨-, t, path1, pcT, tlsT, topT, frameT, scriptT, r13, r15, same⟩ := separatorStore (f := g)
    (fs := fs1) linked room ((keptV 5 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans frame) r0 r2 (closed.trans none) cursor position small execAt write
  have field : Part (E.exec + 36#64, 4) (E.exec, E.execSize) :=
    (Part.at_ (s := (E.exec, 40)) 36#64 4 (by simp)).trans (Part.head E.execSize_ge)
  have keep : Changes (spots E.sp [(88#64, 8)] ++ [(E.exec + 36#64, 4)]) m1 t.mem := by
    rw [same]
    exact .trans (storeLE_changes.mono (by simp [spots])) (storeLE_changes.mono (by simp))
  have skip (o : Word) (i : Nat) (fit : (o + 65760#64).toNat + i ≤ 67616)
      (far : ∀ a ∈ [((88#64 : Word), 8)], SlotsApart a (o, i)) :
      readLE t.mem (E.sp + o) i = readLE m1 (E.sp + o) i := by
    refine keep.read (Clear.apart (r := (E.sp + o, i)) fun q mem => ?_)
    rcases List.mem_append.mp mem with mem | mem
    · exact spots_apart (zs := [(o, i)])
        (fun a mem z mem' => List.mem_singleton.mp mem' ▸ far a mem) q mem _ (by simp [spots])
    · rw [List.mem_singleton.mp mem]
      exact (exec.apart.symm.mono field).mono_right (E.slot o i fit)
  have after : Between H S base start E mine k t.mem { s with
      codeSeparator := some (Script.CodeSeparator.executed next (UInt32.ofNat s.opcodePosition)
        (c.sigVersion = .tapscript)) } L := by
    refine h.frame fixed exec keep (by decide) (by decide) ?_ ?_
      ((skip _ _ (by decide) (by decide)).trans depth)
      ((skip _ _ (by decide) (by decide)).trans h.stage.count)
      ((skip _ _ (by decide) (by decide)).trans position)
      ((skip _ _ (by decide) (by decide)).trans closed) rfl rfl at_.inside fun tap => ?_
    · exact List.forall_mem_singleton.mpr field
    · have gap : Apart (E.exec + 36#64, 4) (E.sp + 88#64, 8) :=
        (exec.apart.symm.mono field).mono_right (E.slot 88#64 8 (by decide))
      rw [same, storeLE_changes.read (Clear.apart (r := (E.sp + 88#64, 8))
        (List.forall_mem_singleton.mpr gap)), StackReads.eight, at_.cursor]
      rfl
    · have size : E.execSize = 121 := ite_eq_left tap
      have whole : ∀ r ∈ spots E.sp [(88#64, 8)], Apart r (E.exec, 121) := fun r mem =>
        size ▸ exec.apart.mono (E.slots (by decide) r mem)
      have still (o n : Nat) (fit : o + n ≤ 121)
          (away : SlotsApart (36#64, 4) (BitVec.ofNat 64 o, n)) :
          Clear (spots E.sp [(88#64, 8)] ++ [(E.exec + 36#64, 4)]) (E.exec + BitVec.ofNat 64 o)
            n := by
        refine Clear.apart (r := (E.exec + BitVec.ofNat 64 o, n)) fun r mem => ?_
        rcases List.mem_append.mp mem with mem | mem
        · exact (whole r mem).mono_right (Part.at_ (s := (E.exec, 121)) _ n (by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact fit))
        · exact List.mem_singleton.mp mem ▸ away.spots
      have old := h.held tap
      refine old.stores keep (fun r mem => ?_) ?_ ?_ fun hash is => ?_
      · rcases List.mem_append.mp mem with mem | mem
        · exact .inl (whole r mem)
        · exact .inr (.inl (List.mem_singleton.mp mem ▸ .refl))
      · rw [same, StackReads.four, Script.Interpreter.codeSeparatorPosition]
        have is : c.sigVersion = .tapscript := around.tap.mp tap
        simp only [is, decide_true, Script.CodeSeparator.executed, ↓reduceIte, Option.bind_some,
          Option.getD_some]
        rw [Counts.low small, UInt32.toNat_ofNat_of_lt' small]
      · exact (keep.read (still 80 8 (by decide) (by decide))).trans old.budget
      · rw [keep.read (still 120 1 (by decide) (by decide)),
          keep.argument (still 88 32 (by decide) (by decide))]
        exact old.filled hash is
  refine .code (path.trans path1) (Handled.loaded fixed after ⟨pcT, topT.trans ((keptV 4 (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans top), frameT, scriptT.trans ((keptV 12
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans script), tlsT,
    path1.direction.trans (path.direction.trans df)⟩ r13 r15 done)

end BtcLean.Impl.ISA.X86.Interpreter
