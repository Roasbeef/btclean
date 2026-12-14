import BtcLean.Impl.ISA.RV64.ExecuteOverFrame
import BtcLean.Impl.ISA.RV64.ExecuteDropRuntime

/-!
  # The linked RV64 conversion on operation 202

  The last NOP follows the same reader and opcode entry as its
  predecessors. This time the opcode method calls the conversion
  trampoline before dispatch.

  Checked claims:
  * The interpreter reaches convT on the local error 15.
  * A response under the ordinary copy contract returns the boxed
    error while preserving the four links and final engine fields.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra g : Word} {s t start : State} {pk : List UInt8}
  {respond : State → Option State} {k n : Nat}

/-- The converted error is nonnil. The four saved links, engine
fields and original protected reads are all still available. -/
def OverCopy (live : Word → Prop) (m : Memory) (old vm ra g : Word) (s : State) : Prop :=
  s.pc = btcdRV64ExecuteOpcodeBase + 402 ∧ s.regs 2 = opcodeBase old ∧ s.regs 27 = g ∧
  s.regs 10 ≠ 0 ∧ Spend.ErrorAt s.mem (s.regs 10) 15 0x5a5886 35 ∧
  OverLinks s.mem old ra ∧ OverFields s.mem vm ∧ Preserved live old 296 m s.mem

/-- At the 202nd OP_NOP, Step reaches the operation limit branch
and calls convT with the local error. The response copies error 15
and restores the link in the opcode method. -/
theorem SingletonReady.boxOver {buf len capacity : Word}
    (req : SingletonReady live m old vm main ra buf len capacity (r 27) (r 10) pk 201 t)
    (path : CheckedTrace p start t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (free : StackClear live old) (clear : Clear old vm 440)
    (frame : DispatchStack p live old vm main)
    (limit : pk.length ≤ 10000) (inside : 202 < pk.length) (nop : pk[202] = 97)
    (drop : DropImages p live old m) (regions : OverLive live protect old vm)
    (runtime : Runtime p respond protect start) :
    ∃ u, ViaConversion p protect respond (btcdRV64ExecuteOpcodeBase + 402) 15 0x5a5886 35
      start u ∧ OverCopy live m old vm ra (r 27) u := by
  obtain ⟨pc, top, g, data, count, _⟩ := id req
  have engine := (returnedFrame h).engine
  obtain ⟨w, run, opcode, published⟩ :=
    req.token h env images ctx free clear limit inside nop
      (repeatSingleton pc top g data env images ctx free engine clear)
  obtain ⟨b, trace, sp, thread, v, addr, _, _, _, _, plain, before, _⟩ :=
    opcode.nopTest data count h env ctx code table free clear frame
  have access := ctx.access.layout
  obtain ⟨_, kept, counted, _⟩ := nopAt_kept 201 free data.2.2.2.2.2.2.2 engine frame
  have image := code.after kept
  have jump := drop.jump.after counted
  have safe := (free _ _ code.2.2.1 code.2.2.2).2.1.storeField 56 104 (by decide)
  have gap := (free _ _ drop.jump.2.2.1 drop.jump.2.2.2).2.1.storeField 56 72 (by decide)
  have write : Span p.writable (opcodeBase old) 104 := access.write.field 56 104 (by decide)
  have align : (opcodeBase old).toNat % 8 = 0 :=
    (Spend.rvSlot (n := 8) access.write access.aligned (by decide) (by decide) (by decide)).1
  obtain ⟨call, last, target, link, stack, tg, ty, src, same⟩ :=
    countOverLimit image.1 image.2.1 (engine.apart image.2.2.1) engine.1.2.1 engine.2.1
      engine.2.2.1 write align sp safe jump.1 jump.2.1 gap addr v plain before
  have reached := path.trans (run.trans (trace.trans last))
  have callMem : call.mem = overStores (nopCountedAt 201 t.mem old vm) (opcodeBase old) := same
  have preservation : Preserved live old 296 m call.mem := by
    rw [callMem]
    intro a j alive outside
    exact (overStores_framed _ _ _ _
      ((free a j alive outside).2.1.storeField 56 72 (by decide))).trans (counted _ _ alive outside)
  have box := drop.convert.after preservation
  have arg : Span p.readable (call.regs 11) 24 := by
    rw [src, opcodeBase, BitVec.add_assoc]
    exact access.read.field 104 24 (by decide)
  have fields : Spend.ErrorAt call.mem (call.regs 11) 15 0x5a5886 35 := by
    rw [same, src]
    exact (overStores_fields _ _).2
  obtain ⟨u, via, dest, back, goroutine, keep, nonzero, copy⟩ :=
    convert runtime reached target box.1 box.2.1 link ty arg fields
  obtain ⟨links, result⟩ := regions.kept keep
    (by rw [callMem]; exact overLinks data.1 clear)
    (by rw [callMem]; exact req.overFields clear published)
  refine ⟨u, via, dest, back.trans stack, goroutine.trans (tg.trans thread), nonzero,
    copy, links, result, ?_⟩
  intro a j alive outside
  exact (keep.read (regions.outside a j alive outside)).trans (preservation a j alive outside)

end BtcLean.Impl.ISA.RV64.Execute
