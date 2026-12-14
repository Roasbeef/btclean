import BtcLean.Impl.ISA.X86.EngineParseInput
import BtcLean.Impl.ISA.X86.EngineParsed
import BtcLean.Impl.ISA.X86.ParseRejected

/-!
  # The x86-64 constructor after a failed parse

  A non-nil error makes the constructor return immediately. The engine
  and script array have been allocated, but this path does not request
  either execution stack.

  Checked claims:
  * The constructor returns a nil engine and both error words unchanged.
  * The protected error code and names survive both object allocations,
    the loop saves and any preceding successful parse.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp fs bp ra : Word} {f : Flags}

/-- A nonzero error makes NewEngine restore the caller and return
a nil engine with the parser's two unchanged error words. -/
theorem rejectParse (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (read : UserSpan p.readable sp 296) (stack : r 4 = sp + 8) (bad : r 0 ≠ 0)
    (saved : readLE m (sp + 192) 8 = bp)
    (address : readLE m (sp + 200) 8 = ra) (canonical : ra.toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64NewEngineBase + 1212, r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 208 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
      t.regs 0 = 0 ∧ t.regs 3 = r 0 ∧ t.regs 1 = r 3) := by
  have exec : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [ite_eq_right (fun h => bad (beq_iff_eq.mp h))]
  x86_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
  have target : (readLE m (sp + 200) 8).toNat < 2 ^ 47 := by rwa [address]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, address, rfl, saved⟩

/-- Both object allocations preserve the helper images. The error
helpers also protect the constructor code and the two caller words. -/
structure ErrorImage (p : Permissions) (live protect : Word → Prop) (m : Memory)
    (sp : Word) : Prop where
  /-- The parser and helper entries are mapped at constructor entry. -/
  support : Parse.ErrorSupport p protect m (child sp)
  /-- Allocation preserves the string helper. -/
  concat : Span live btcdAMD64ConcatString4Base btcdAMD64ConcatString4.size
  /-- Allocation preserves the conversion helper. -/
  box : Span live btcdAMD64ConvTBase btcdAMD64ConvT.size
  /-- The constructor code stays live throughout error construction. -/
  engine : (Next.writes (child sp) (child sp + 112)).Image protect m
    btcdAMD64NewEngineBase btcdAMD64NewEngine
  /-- The caller's saved frame pointer and return address both stay live. -/
  caller : Span protect (sp + 192) 16

variable {live protect : Word → Prop} {heap : Memory} {g data : Word} {bytes : List UInt8}

private theorem writableApart {a b : Word} {n k : Nat}
    (write : UserSpan p.writable a n) (text : UserSpan p.executable b k) :
    DisjointRead a n b k := by
  intro i hi
  by_contra! inside
  have bad := (write.2 _ inside).2
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a, BitVec.sub_add_cancel] at bad
  exact p.protectedCode _ (text.2 i hi).2 bad

/-- Original helper images, opcode names and stack permissions still
supply the error layout at a reached parser call. -/
theorem ErrorImage.after (h : ErrorImage p live protect m sp)
    (env : Setup p live sp m) (image : ParserImage p live m sp g)
    (outside : OutsideTables sp 296 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (kept : Core.Heap.Preserved live sp 296 m heap) :
    Parse.ErrorSupport p protect heap (child sp) := by
  have a := h.support
  have layout := a.layout
  let area : Footprint := ⟨sp, 296, sp, sp⟩
  have prev : area.Preserves live m heap := fun a n span sep => kept a n span sep.1
  have table := outside.2.2.1
  have names := prev.names layout.names image.records
    ⟨table, fun i hi => le_trans (by decide : 8 ≤ 296) (table i hi),
      fun i hi => le_trans (by decide : 88 ≤ 296) (table i hi)⟩
  refine ⟨?_, a.access, a.concat, a.box, ⟨(image.parser.after kept).1, a.parser.2⟩, a.caller⟩
  refine ⟨⟨(image.next.after kept).1, layout.code.2⟩, ⟨?_, layout.concat.2⟩, ⟨?_, layout.box.2⟩,
    names, layout.table, layout.records, layout.data, layout.separate, layout.receiver,
    layout.caller, layout.ret, layout.link, layout.nested, layout.saved, layout.localArea,
    layout.access, layout.barrier, layout.flag⟩
  · exact kept.mapped h.concat (writableApart env.write a.concat) layout.concat.1
  · exact kept.mapped h.box (writableApart env.write a.box) layout.box.1

/-- The nested tokenizer's writes miss both words saved for the
constructor's caller. -/
theorem childAway (sp : Word) {off : Word} (low : 192 ≤ off.toNat) (high : off.toNat ≤ 200) :
    (Next.writes (child sp) (child sp + 112)).Away (sp + off) 8 := by
  have eq : sp + off = child sp + (232 + off) := by rw [← BitVec.add_assoc, child_top]
  rw [eq]
  apply Parse.callerAway
  all_goals
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
    omega

end BtcLean.Impl.ISA.X86.NewEngine
