import BtcLean.Impl.ISA.RV64.ExecuteContinue
import BtcLean.Impl.ISA.RV64.ExecuteRepeatData

/-!
  # A second Step and Next after OP_0 on RV64

  For a nonterminal push, Step keeps the engine on the current
  script. The execution loop uses the saved receiver to call Step
  again with the caller links and engine state intact.

  Checked claims:
  * The first Step returns false and nil with opcode index one.
  * The next Step reaches Next on the same in-engine tokenizer.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Tokenizer (oneMemory)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra : Word} {s t : State} {pk : List UInt8}
  {respond : State → Option State}

/-- A first zero followed by more script bytes reaches the Step
return without dropping the alternate stack or switching scripts. -/
theorem AfterZero.more (req : AfterZero live m s.mem old vm main ra (r 27) t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (clear : Clear old vm 440) (frame : DispatchStack p live old vm main)
    (size : r 11 = word pk.length) (more : 1 < pk.length) (limit : pk.length ≤ 10000) :
    CheckedArrives p t (fun u =>
      u.pc = btcdRV64EngineStepBase + 1236 ∧ u.regs 2 = base old ∧ u.regs 27 = r 27 ∧
      u.mem = beforeDrop s.mem old vm main ra) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, nil, _, mem, header, _, kept⟩ := req
  dsimp only at addr top thread nil mem header kept
  subst pc out
  have data := returnedFrame h
  have layout := ctx.access.layout
  have method := images.method.after kept
  have one : readLE (afterZero s.mem old vm main ra) (vm + 296) 8 = 1 := by
    simpa [BitVec.add_assoc] using header.2.1
  obtain ⟨idx, alt, _⟩ := afterZero_counts h clear frame ra
  obtain ⟨⟨pc, a, out⟩, run, ready, stack, g, receiver, same⟩ :=
    stackLimit method.1 method.2.1 (region layout.read env.read)
      (aligned layout.read layout.aligned) data.engine.1.2.1 data.engine.2.2.1
      top nil (afterZero_receiver h clear ra) one alt
  dsimp only at ready stack g receiver same
  subst pc out
  obtain ⟨cursor, len, err⟩ := opcodeMemory_token h clear ra 0
  have length : signed32 (word pk.length) = (pk.length : Int) := by
    unfold signed32 word
    rw [BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide), ← BitVec.ofInt_natCast]
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  have next : signed32 1 < signed32 (word pk.length) := by
    rw [length, show signed32 1 = 1 by decide]
    omega
  obtain ⟨u, path, dest, baseEq, threadEq, memory⟩ :=
    moreBytes method.1 method.2.1 (data.engine.apart method.2.2.1)
      data.engine.1.2.1 data.engine.2.1 data.engine.2.2.1 receiver idx
      ((afterZero_engine h clear frame (by decide) (by decide) ra).trans err)
      (by
        rw [(afterZero_engine h clear frame (by decide) (by decide) ra).trans cursor,
          (afterZero_engine h clear frame (by decide) (by decide) ra).trans (len.trans size)]
        exact next)
  exact ⟨u, run.trans path, dest, baseEq.trans stack, threadEq.trans (g.trans thread), memory⟩

/-- The linked Step return, loop and second Step prologue reach
Next with the original execution stack and goroutine. -/
theorem repeatSingleton {buf len capacity : Word} (pc : t.pc = btcdRV64EngineStepBase + 1236)
    (top : t.regs 2 = base old) (g : t.regs 27 = r 27)
    (data : SingletonData live m old vm main ra buf len capacity t.mem)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk) (free : StackClear live old)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440) :
    CheckedArrives p t (ToNext t.mem (base old) vm (r 27)) := by
  obtain ⟨addr, rs, out⟩ := t
  dsimp only at pc top g data ⊢
  subst addr
  obtain ⟨calls, plain, _, _, _, _, _, kept⟩ := data
  have layout := ctx.access.layout
  have frame := region layout.read env.read
  have align := aligned layout.read layout.aligned
  have method := images.method.after kept
  have loop := images.loop.after kept
  have access : DataAccess p.readable (base old) 8 :=
    ⟨align, by simpa using frame.field 0 8 (by decide)⟩
  obtain ⟨_, ⟨pc, a, mem⟩, path, _, last, dest, sp, thread, same, more, nil, _⟩ :=
    leaveMore method.1 method.2.1 top (by simpa using calls.1 :
      readLE out (base old) 8 = btcdRV64ExecuteLoopBase + 40) (by decide) access
  dsimp only at dest sp thread same more nil
  subst pc mem
  obtain ⟨⟨pc, b, mem⟩, run, start, link, stack, ptr, tg, same⟩ :=
    again loop.1 loop.2.1 frame align sp more nil calls.2.2.2.2
  dsimp only at start link stack ptr tg same
  subst pc mem
  have reg := tg.trans (thread.trans g)
  have bound := (enough layout.write env.write ctx.room).2.1
  obtain ⟨u, step, req⟩ := callNext method.1 method.2.1 (reuse free images.method).2.2.2
    (region layout.write env.write) align engine.1.2.1 engine.2.2.1 (separate clear).1
    plain.1 plain.2.1 (.inr rfl) link stack ptr (by rw [reg]; exact ctx.access.guard)
    (by rw [reg, kept _ _ ctx.guard ctx.apart]; exact bound)
  rw [reg] at req
  exact ⟨u, (path.tail last).trans (run.trans step), req⟩

/-- With a nil operand, Step returns to the loop and enters the next
tokenizer call with its original receiver and goroutine. -/
theorem repeatStep (pc : t.pc = btcdRV64EngineStepBase + 1236)
    (top : t.regs 2 = base old) (g : t.regs 27 = r 27)
    (data : StepData live m old vm main ra t.mem)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk) (free : StackClear live old)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440) :
    CheckedArrives p t (ToNext t.mem (base old) vm (r 27)) :=
  repeatSingleton pc top g data env images ctx free engine clear

/-- With an empty scriptSig and a bounded width-one scriptPubKey
starting with zero and at least one further byte, Execute reaches
the second Next call with its first item preserved. -/
theorem secondNext (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (frame : DispatchStack p live old vm main)
    (item : Clear old main 24)
    (size : r 11 = word pk.length) (more : 1 < pk.length) (limit : pk.length ≤ 10000)
    (zero : pk[0] = 0) (ra : Word) :
    CheckedArrives p (invoke s ra)
      (ToNext (beforeDrop s.mem old vm main ra) (base old) vm (r 27)) := by
  obtain ⟨t, run, req⟩ := firstZero ret env images ctx code dispatch table stack free apart
    frame size (by omega) limit zero ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨u, step, pc, top, g, mem⟩ := req.more success env images ctx clear frame size more limit
  obtain ⟨v, path, result⟩ := repeatStep pc top g
    (by rw [mem]; exact repeat_data success clear item frame free ra :
      StepData live m old vm main ra u.mem)
    env images ctx free (returnedFrame success).engine clear
  rw [mem] at result
  exact ⟨v, run.trans (step.trans path), result⟩

end BtcLean.Impl.ISA.RV64.Execute
