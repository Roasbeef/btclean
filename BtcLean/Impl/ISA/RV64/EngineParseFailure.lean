import BtcLean.Impl.ISA.RV64.EngineParseInput
import BtcLean.Impl.ISA.RV64.EngineParsed
import BtcLean.Impl.ISA.RV64.EvalReaderVector
import BtcLean.Impl.ISA.RV64.ParseRejected

/-!
  # The RV64 constructor after a failed parse

  A non-nil parser error makes the constructor return immediately.
  The engine and script array have already been allocated. None of
  the stack allocation requests is needed on this path.

  Checked claims:
  * A non-nil parser error is returned unchanged with a nil engine.
  * The protected error layout at constructor entry is still available
    after the constructor writes, allocations and any successful parse.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp ra : Word}

/-- A nonzero parser error makes NewEngine restore its caller and
return a nil engine together with both unchanged interface words. -/
theorem rejectParse (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (read : DataAccess p.readable sp 8) (stack : r 2 = sp)
    (bad : r 10 ≠ 0) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra) :
    RunToRet (some p) ⟨btcdRV64NewEngineBase + 930, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 200 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
      t.regs 11 = r 10 ∧ t.regs 12 = r 11 ∧ t.mem = m) := by
  have exec : Need (some p)
      (fun p => TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [ite_eq_right (fun h => bad (beq_iff_eq.mp h))]
  rv_block mapped
  rw [stack, saved, even]
  exact ⟨read, rfl, rfl, trivial⟩

/-- Code and stack protection for the malformed-input path. The two
allocators protect live code while the error helpers additionally
protect the active constructor and parser links. -/
structure ErrorImage (p : Permissions) (live protect : Word → Prop) (m : Memory)
    (sp : Word) : Prop where
  /-- The parser and both helper entries are mapped at constructor entry. -/
  support : Parse.ErrorSupport p protect m (child sp)
  /-- Allocation preserves the concatenation trampoline. -/
  toString : Span live btcdRV64ConcatString4TrampolineBase btcdRV64ConcatString4Trampoline.size
  /-- Allocation preserves the conversion trampoline. -/
  toBox : Span live btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size
  /-- Allocation preserves the concatenation helper. -/
  concat : Span live btcdRV64ConcatString4Base btcdRV64ConcatString4.size
  /-- Allocation preserves the conversion helper. -/
  box : Span live btcdRV64ConvTBase btcdRV64ConvT.size
  /-- Error construction preserves the constructor code. -/
  engine : Span protect btcdRV64NewEngineBase btcdRV64NewEngine.size
  /-- Error construction preserves the constructor's caller link. -/
  link : Span protect sp 8

variable {live protect : Word → Prop} {heap : Memory} {g data : Word} {bytes : List UInt8}

/-- The original linked code, opcode name fields and live stack ranges
supply the error layout at the parser call. -/
theorem ErrorImage.after (h : ErrorImage p live protect m sp)
    (env : Setup p live sp m) (image : ParserImage p live m sp g)
    (outside : OutsideTables sp 296 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (kept : Core.Heap.Preserved live sp 296 m heap) :
    Parse.ErrorSupport p protect heap (child sp) := by
  have a := h.support
  have layout := a.layout
  have ex := a.access 0
  let area : Footprint := ⟨sp, 296, sp, sp⟩
  have prev : area.Preserves live m heap := fun a n span sep => kept a n span sep.1
  have table := outside.2.2.1
  have names := prev.names layout.names image.records
    ⟨table, fun i hi => le_trans (by decide : 8 ≤ 296) (table i hi),
      fun i hi => le_trans (by decide : 88 ≤ 296) (table i hi)⟩
  refine ⟨?_, a.access, a.concat, a.box, ⟨(image.parser.after kept).1, a.parser.2⟩, a.link⟩
  refine ⟨⟨(image.next.after kept).1, layout.code.2⟩, ⟨?_, layout.toString.2⟩,
    ⟨?_, layout.toBox.2⟩, ⟨?_, layout.concat.2⟩, ⟨?_, layout.box.2⟩,
    names, layout.table, layout.records, layout.data, layout.separate, layout.receiver,
    layout.link, layout.saved, layout.localArea, layout.access, layout.barrier, layout.flag⟩
  · exact kept.mapped h.toString (Eval.writableApart env.write ex.toString.2) layout.toString.1
  · exact kept.mapped h.toBox (Eval.writableApart env.write ex.toBox.2) layout.toBox.1
  · exact kept.mapped h.concat (Eval.writableApart env.write a.concat) layout.concat.1
  · exact kept.mapped h.box (Eval.writableApart env.write a.box) layout.box.1

/-- The tokenizer's local frame, receiver spill and receiver cannot
overlap the constructor's saved return address. -/
theorem childAway (sp : Word) :
    (Next.writes (child sp) (child sp + 112)).Away sp 8 := by
  have top := child_top sp
  unfold Footprint.Away Next.writes Next.frame
  dsimp only
  have same : child sp + -104 + 112 = child sp + 8 := by
    rw [BitVec.add_assoc]
    rfl
  rw [same]
  conv => arg 1; arg 3; rw [← top]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm (child sp),
      BitVec.add_sub_cancel, BitVec.toNat_sub]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceNeg, BitVec.ofNat_eq_ofNat]
    omega
  · simpa only [top] using (show Apart (child sp + 8) (child sp + 224) 8 from
      DisjointRead.atOffsets _ (by decide))
  · simpa only [top] using
      (show DisjointRead (child sp + 112) 88 (child sp + 224) 8 from
        DisjointRead.atOffsets _ (by decide))

end BtcLean.Impl.ISA.RV64.NewEngine
