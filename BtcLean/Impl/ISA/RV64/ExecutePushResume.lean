import BtcLean.Impl.ISA.RV64.ExecutePushReady
import BtcLean.Impl.ISA.RV64.ExecuteNopAdvance

/-!
  # The checked RV64 Step return before a following opcode

  A data push may occupy several script bytes. The engine's index
  increases by one before the nonterminal return to the loop.

  Checked claims:
  * With an empty alternate stack, main depth at most 1000 passes
    the linked aggregate bound.
  * A byte cursor strictly below the original script length leads
    to a checked Step return and the next call to Step.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

/-- An empty alternate stack and bounded main depth reach the
linked opcode index update after a successful opcode. -/
theorem stackLimitPush (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (top : r 2 = sp) (nil : r 10 = 0) (saved : readLE m (sp + 264) 8 = vm)
    (depth : readLE m (vm + 296) 8 = word d) (bound : d ≤ 1000)
    (empty : readLE m (vm + 328) 8 = 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 214, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase + 240 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = vm ∧ t.mem = m) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  simp only [top, saved, depth, empty]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  iterate 2 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [show word d + 0 = word d from BitVec.add_zero _, extend_small (by omega),
    word_signed (by omega),
    ite_eq_right (by change ¬decide ((1000 : Int) < ↑d) = true; simp; omega)]
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl⟩

/-- With room for the aggregate stack and remaining script bytes,
Step returns false and nil. The loop calls Step again with exactly
one more opcode consumed, at the same byte cursor and charge. -/
theorem PushAfter.nextStep
    (h : PushAfter live m old vm main ra g data index bytes pos capacity.toNat d ordinal count t)
    (ctx : ParseInput p live m old g data capacity bytes)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old g)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (size : bytes.length ≤ 10000) (inside : pos < bytes.length) (bound : d ≤ 1000) :
    Returns p t (fun back =>
      back.pc = btcdRV64ExecuteLoopBase + 40 ∧ back.regs 2 = base old + 256 ∧
      back.regs 27 = g ∧ back.regs 10 = 0 ∧ back.regs 11 = 0 ∧ back.regs 12 = 0 ∧
      back.mem = storeLE 8 t.mem (vm + 160) (word (ordinal + 1)) ∧
      CheckedArrives p back (fun u =>
        u.mem = back.mem ∧ PushReady live m old vm main ra g data index bytes pos capacity.toNat d
          (ordinal + 1) count u)) := by
  obtain ⟨pc, rs, out⟩ := t
  have addr : pc = btcdRV64EngineStepBase + 214 := h.pc
  subst pc
  have layout := ctx.access.layout
  have frame := region layout.read env.read
  have align := aligned layout.read layout.aligned
  have method := images.method.after h.kept
  have head := h.header
  have depth : readLE out (vm + 296) 8 = word d := by simpa [BitVec.add_assoc] using head.2.1
  obtain ⟨⟨pc, a, mem⟩, run, ready, stack, tg, receiver, same⟩ :=
    stackLimitPush (r := rs) method.1 method.2.1 frame align engine.1.2.1 engine.2.2.1
      h.top h.nil h.calls.2.2.1 depth bound h.fields.2.2.2.2.2
  dsimp only at ready stack tg receiver same
  subst pc mem
  have view := h.input.view
  have cursor : signed32 (readLE out (vm + 204) 4) = (pos : Int) := by
    simpa [BitVec.add_assoc] using view.cursor
  have nil : readLE out (vm + 248) 8 = 0 := by simpa [BitVec.add_assoc] using h.input.clear
  obtain ⟨⟨pc, b, heap⟩, more, ret, top, tg', stored⟩ :=
    moreBytes method.1 method.2.1 (engine.apart method.2.2.1)
      engine.1.2.1 engine.2.1 engine.2.2.1 receiver h.opcode nil
      (by rw [cursor, signedLength view size]; omega)
  dsimp only at ret top tg' stored
  subst pc
  rw [show word ordinal + 1 = word (ordinal + 1) from BitVec.ofNat_add_ofNat ordinal 1] at stored
  have keep : Preserved live old 296 m heap := by
    rw [stored]
    exact engine.preserved h.kept (Framed.write (by decide) (fun _ _ _ => rfl))
  have slot (off : Word) (fits : off.toNat + 8 ≤ 296) :
      readLE heap (base old + off) 8 = readLE out (base old + off) 8 := by
    have sep := (separate clear).1.flip.storeField 160 8 (by decide)
    rw [stored]
    exact DisjointRead.read_store (by simpa using sep.field off.toNat 8 fits) _ _
  have saved : readLE heap (base old) 8 = btcdRV64ExecuteLoopBase + 40 := by
    simpa using (slot 0 (by decide)).trans h.calls.1
  have link : DataAccess p.readable (base old) 8 :=
    ⟨align, by simpa using frame.field 0 8 (by decide)⟩
  obtain ⟨before, ⟨pc, c, mem⟩, path, decoded, last, dest, sp, thread, same, againFlag, ok, err⟩ :=
    leaveMore (images.method.after keep).1 method.2.1 (top.trans stack) saved (by decide) link
  dsimp only at dest sp thread same againFlag ok err
  subst pc mem
  have goroutine : c 27 = g := thread.trans (tg'.trans (tg.trans h.thread))
  refine ⟨before, _, run.trans (more.trans path), decoded, last, rfl, sp, goroutine,
    againFlag, ok, err, stored, ?_⟩
  have loop := images.loop.after keep
  obtain ⟨u, check, start, call, rsp, ptr, sg, eq⟩ :=
    again loop.1 loop.2.1 frame align sp againFlag ok ((slot 288 (by decide)).trans h.calls.2.2.2.2)
  exact ⟨u, check, eq, h.updated image ctx env engine clear start call rsp ptr
    (sg.trans goroutine) (eq.trans stored)⟩

end BtcLean.Impl.ISA.RV64.Execute
