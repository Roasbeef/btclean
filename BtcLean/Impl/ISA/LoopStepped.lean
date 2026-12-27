import BtcLean.Impl.ISA.LoopLanded
import BtcLean.Script.Interpreter.SeparatorPosition

/-!
  # One opcode of btcd's loop

  Checked claims:
  * If executeOpcode returned nil and the two stacks are not too large, then
    the memory is ready for the next opcode, with the state of the reference
    after one step.
  * If executeOpcode returned an error or the stacks are too large, then the
    step of the reference fails.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ExecState ScriptError Token)
open BtcLean.Script.Interpreter (step)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g err conds : Word} {I J : Word → Prop}
  {cost k room n : Nat} {m mid heap out : Memory} {j : Job} {w : Turn} {ctx : Script.Context}
  {t : Token} {rest : List UInt8} {st new : ExecState} {e : ScriptError} {pl : Place}

/-- The number of the opcode is not a part of the state in memory. -/
theorem Holds.numbered (h : Holds p H a I ctx pl conds room st m) (n : Nat) :
    Holds p H a I ctx pl conds room { st with opcodePosition := n } m :=
  ⟨h.owned, h.apart, h.still, h.clear, h.engine, h.stack, h.altStack, h.record, h.conditions,
    h.count, h.separator, h.tap⟩

/-- One step of the reference is the rule of executeOpcode and the size check. -/
theorem step_ok (ok : fetchRule j.ctx (w.fetched j k t) = .ok new)
    (small : new.stack.length + new.altStack.length ≤ 1000) :
    step j.ctx t (w.pos + t.byteSize) w.st =
      .ok { new with opcodePosition := new.opcodePosition + 1 } := by
  change (fetchRule j.ctx (w.fetched j k t) >>= Script.Interpreter.checkStackSize) = _
  rw [ok]
  exact ite_eq_right (Nat.not_lt.mpr small)

/-- An error of executeOpcode is an error of the step. -/
theorem step_error (bad : fetchRule j.ctx (w.fetched j k t) = .error e) :
    step j.ctx t (w.pos + t.byteSize) w.st = .error e := by
  change (fetchRule j.ctx (w.fetched j k t) >>= Script.Interpreter.checkStackSize) = _
  rw [bad]
  rfl

/-- Too many items are an error of the step. -/
theorem step_large (ok : fetchRule j.ctx (w.fetched j k t) = .ok new)
    (large : 1000 < new.stack.length + new.altStack.length) :
    step j.ctx t (w.pos + t.byteSize) w.st = .error .stackSize := by
  change (fetchRule j.ctx (w.fetched j k t) >>= Script.Interpreter.checkStackSize) = _
  rw [ok]
  exact ite_eq_left large

/-- After the store of the opcode index the memory is ready for the next
opcode. -/
theorem Landed.ready (h : Primed (j.under k) w m) (lt : w.pos < j.ctx.script.length)
    (read : Token.read j.ctx.script[w.pos] (j.ctx.script.drop (w.pos + 1)) = some (t, rest))
    (left : Spend.Parses rest) (ok : fetchRule j.ctx (w.fetched j k t) = .ok new)
    (land : Landed j w (w.pos + t.byteSize) new J conds room cost m out)
    (small : new.stack.length + new.altStack.length ≤ 1000)
    (store : GoSpent j.H w.a.sp [(w.a.sp + word 8, 8), (j.pl.vm + 160, 8)] 0 out heap) :
    Ready (j.under k) (w.after (w.pos + t.byteSize) new J conds room) heap ∧
      Went (j.under k) w (w.after (w.pos + t.byteSize) new J conds room) cost m heap := by
  have top : 16 ≤ w.a.top := h.area.2
  have wide : GoSpent j.H w.a.sp (stepWords w.a.sp j.pl.vm) 0 out heap :=
    store.wider (fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> simp [stepWords]) le_rfl
  obtain ⟨same, script, frame, holds⟩ := land.holds.between land.frame top wide
  have cursor := Spend.tokenCursor lt read
  have fits : w.pos + t.byteSize ≤ j.ctx.script.length := by omega
  have short : j.ctx.script.length < 2 ^ 31 := h.holds.engine.size.2.2
  have count : new.opcodePosition = w.st.opcodePosition := Script.Interpreter.dispatch_pos ok
  have before : w.st.opcodePosition ≤ w.pos := h.position.2
  have own := land.holds.steps.2
  have record : ∀ x, Hits (j.pl.vm + 176, 112) x → heap x = out x := by
    intro x hit
    obtain ⟨i, lt', rfl⟩ := hit.offset
    refine store.kept _ (own.safe.2 i lt') fun r mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact land.frame.held.off_high (own.off.2 i lt') (by omega)
    · have := own.read.1
      have base : (j.pl.vm + 176).toNat = j.pl.vm.toNat + 176 := by
        have := land.holds.engine.read.1
        rw [BitVec.toNat_add]
        change (_ + 176) % _ = _
        omega
      have base' : (j.pl.vm + 160).toNat = j.pl.vm.toNat + 160 := by
        have := land.holds.engine.read.1
        rw [BitVec.toNat_add]
        change (_ + 160) % _ = _
        omega
      dsimp only at lt' ⊢
      rw [BitVec.toNat_sub, base', BitVec.toNat_add, base, word, BitVec.toNat_ofNat]
      omega
  obtain ⟨token, number⟩ := land.token.1.kept record own.read.1
  have words : ∀ r ∈ scriptWords j.pl.vm, ∀ x, Hits r x → heap x = m x := fun r mem x hit =>
    (script r mem x hit).trans (land.script r mem x hit)
  have suffix : rest = j.ctx.script.drop (w.pos + t.byteSize) := by
    rw [← cursor.1]
    exact cursor.2.2
  have fee : (j.ctx.script.length - w.pos) * j.fee + j.hoard w.st.validationWeight w.room +
    w.spare ≤ j.H.room m := h.enough
  refine ⟨?_, ?_, land.went.same, land.went.inputs, land.went.place⟩
  · exact {
      frame := frame
      area := h.area
      holds := holds.numbered _
      small := small
      token := ⟨token, fits⟩
      position := by
        refine ⟨?_, ?_⟩
        · change (readLE heap (j.pl.vm + 208) 4).truncate 32 + 1 =
            BitVec.ofNat 32 (new.opcodePosition + 1)
          rw [number, land.token.2, count, word, BitVec.ofNat_add,
            BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide)]
          rfl
        · change new.opcodePosition + 1 ≤ w.pos + t.byteSize
          omega
      nested := by
        have one : new.conditions.length ≤ w.st.conditions.length + 1 := dispatch_one ok
        have := h.nested
        change new.conditions.length ≤ new.opcodePosition + 1
        omega
      parses := by
        change Spend.Parses (j.ctx.script.drop (new.codeSeparator.elim 0 (·.byteAfter)))
        rcases Script.Interpreter.dispatch_separator ok with old | moved
        · rw [old]
          exact h.parses
        · rw [moved]
          exact suffix ▸ left
      reaches := by
        change ∃ before, Token.readAll
          (j.ctx.script.drop (new.codeSeparator.elim 0 (·.byteAfter))) = before ++ _
        rcases Script.Interpreter.dispatch_separator ok with old | moved
        · obtain ⟨before, eq⟩ := h.reaches
          refine ⟨before ++ [t], ?_⟩
          rw [old]
          refine eq.trans ?_
          rw [List.append_assoc]
          refine congrArg (before ++ ·) ?_
          change Token.readAll (j.ctx.script.drop w.pos) = _
          rw [List.drop_eq_getElem_cons lt, Token.readAll_of_read_some read, suffix]
          rfl
        · rw [moved]
          exact ⟨[], rfl⟩
      parsed := suffix ▸ left
      mode := fun u mem => by
        have old := h.mode u (by
          change u ∈ Token.readAll (j.ctx.script.drop w.pos)
          rw [List.drop_eq_getElem_cons lt, Token.readAll_of_read_some read]
          exact .tail _ (suffix ▸ mem))
        have part (off : Nat) (le : off + 8 ≤ 32) := read_part (k := 8)
          (words (j.pl.vm + 384, 32) (.tail _ (.head _)))
          (h.holds.still (j.pl.vm + 384, 32) (.tail _ (.tail _ (.head _)))).read.1 le
        refine old.kept ?_ ?_
        · have := part 0 (by decide)
          rwa [show j.pl.vm + 384 + word 0 = j.pl.vm + 384 from BitVec.add_zero _] at this
        · have := part 8 (by decide)
          rwa [show j.pl.vm + 384 + word 8 = j.pl.vm + 392 from BitVec.add_assoc _ _ _] at this
      extra := j.steady _ _ _ _ h.extra fun x mem =>
        ⟨.inl mem, (same x (.inl mem)).trans (land.same x mem)⟩
      enough := by
        have one := land.went.spent.grown.room
        have two := wide.grown.room
        have split : (j.ctx.script.length - (w.pos + t.byteSize)) * j.fee + j.fee ≤
            (j.ctx.script.length - w.pos) * j.fee := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ (by omega)
        have paid := land.paid
        change (j.ctx.script.length - (w.pos + t.byteSize)) * j.fee +
          j.hoard new.validationWeight room + w.spare ≤ j.H.room heap
        omega }
  · refine ⟨?_, fun x safe away => ?_⟩
    · have := land.went.spent.grown.trans wide.grown
      rwa [Nat.add_zero] at this
    · exact (wide.kept x (safe.grown land.went.spent.grown) (outside_loop away).1).trans
        (land.went.spent.kept x safe away)

end BtcLean.Impl.ISA.Loop
