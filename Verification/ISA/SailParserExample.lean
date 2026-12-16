import SailScript
import BtcLean.Impl.ISA.RV64.EngineWitnessSetup
import BtcLean.Impl.ISA.RV64.EngineParseInput

/-!
  # Ordinary RAM for the linked btcd parser

  The existing constructor example allows reads throughout the
  low address space. For Sail, allow reads below the interrupt
  controller and inside the seven heap windows. Keep the original
  write and execute permissions.

  Checked claims:
  * Every parser and tokenizer read in the caller's two scripts
    fits in ordinary memory under the tighter permissions.
  * From the concrete constructor entry the checked loop calls the
    parser on the nil unlocking script and the OP_1 locking script.
    Sail agrees through both returns, including every Next call.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open NewEngine EngineWitness

set_option maxRecDepth 16384

/-- The parser can read the low text, data and stack region and
the fixture's heap windows. Writes and fetches are unchanged. -/
def parserRAM : Permissions :=
  { permissions with
    readable := fun x => x.toNat < 0x2000000 ∨ (0x4000000 ≤ x.toNat ∧ x.toNat < 0x4070000) }

private theorem lowRead {a : Word} {n : Nat} (hi : a.toNat + n ≤ 0x2000000) :
    Span parserRAM.readable a n :=
  interval (by omega) (fun _ _ h => .inl (h.trans_le hi))

private theorem rowRead (op : UInt8) :
    Span parserRAM.readable (record btcdRV64OpcodesBase op + 24) 8 := by
  have eq : op.toBitVec.zeroExtend 64 = BitVec.ofNat 64 op.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  have table : Span parserRAM.readable btcdRV64OpcodesBase (256 * 32) := lowRead (by decide)
  have small := op.toNat_lt
  have row := table.field (op.toNat * 32) 32 (by omega)
  rw [record, eq]
  rw [BitVec.ofNat_mul] at row
  exact row.field 24 8 (by decide)

/-- A script below the interrupt controller has all its original
parser permissions under the restricted map, including reads of
the current opcode's width and the tokenizer's return link. -/
theorem parserReadable {data : Word} {bytes : List UInt8}
    (ctx : Parse.Readable permissions (child old) (regs 27) data bytes)
    (fit : data.toNat + bytes.length ≤ 0x2000000) :
    Parse.Readable parserRAM (child old) (regs 27) data bytes := by
  have l := ctx.layout
  refine ⟨⟨l.parser, l.separate, lowRead (by decide), l.write, l.aligned, l.next, l.away,
    l.spill, l.reload.1, lowRead (by decide)⟩, ⟨ctx.guard.1, lowRead (by decide)⟩,
    ctx.guardFrame, ctx.guardSpill, ctx.tables, ctx.spill, ctx.separate,
    ⟨ctx.barrier.1, lowRead (by decide)⟩, ctx.flag, ctx.flagSpill, ?_⟩
  intro i hi
  obtain ⟨slot, probe, _, width⟩ := ctx.lookup i hi
  exact ⟨⟨slot.1, lowRead (by decide)⟩, ⟨probe.1, lowRead (by decide)⟩, lowRead fit,
    width.1, rowRead _⟩

/-- Neither a readable nor a writable address in this permission
map can refer to the interrupt controller or exceed the RAM limit. -/
theorem ordinaryParser : UserRAM parserRAM := by
  intro a h
  simp only [parserRAM, permissions] at h
  omega

/-- A call from the constructor on a represented low script
returns to its saved link with a nil interface. Sail agrees on
the parser, every tokenizer call and the return instruction. -/
theorem paired_atConstructor {data cap cursor : Word} {bytes : List UInt8} {i : Nat}
    {heap : Memory} {s : State}
    (ctx : ParseInput permissions live memory old (regs 27) data cap bytes)
    (fit : data.toNat + bytes.length ≤ 0x2000000)
    (kept : Core.Heap.Preserved live old 296 memory heap)
    (req : ParseRequest heap old (regs 27) cursor data (word bytes.length) cap i s) :
    PairedReturnIn parserRAM ParserImages s (fun t =>
      Parse.Success (child old) (btcdRV64NewEngineBase + 930) (regs 27) t ∧
      AfterParse old cursor i heap t.mem) := by
  obtain ⟨pc, rs, out⟩ := s
  obtain ⟨dest, link, stack, thread, version, ptr, len, capacity, mem⟩ := req
  dsimp only at dest link stack thread version ptr len capacity mem
  subst pc out
  have prev := kept.trans (Core.Heap.of_framed (saveIteration_framed heap old cursor i))
  have image := locking.image
  have access : Parse.Readable parserRAM (child old) (rs 27) (rs 11) bytes := by
    rw [thread, ptr]
    exact parserReadable ctx.access fit
  have contents : ∀ j (hj : j < bytes.length),
      saveIteration heap old cursor i (rs 11 + word j) = bytes[j].toBitVec := by
    intro j hj
    rw [ptr]
    exact (prev.byte ctx.backing ctx.outside.1 hj).trans (ctx.contents j hj)
  have result := paired_checkScriptParses ordinaryParser access (image.parser.after prev).1
    (image.next.after prev).1 (stack.trans (child_top old).symm) version len
    (by rw [link]; decide +kernel)
    (by rw [thread, prev _ _ image.guard image.apart]; exact image.room)
    (setup.after prev).disabled contents (image.afterTables ctx.outside prev) (by omega)
    (by rw [capacity]; exact ctx.fits) (by rw [capacity]; exact ctx.limit) ctx.valid
  rw [link, thread] at result
  exact result

/-- Both paired calls arise from the checked constructor loop.
The first call uses a nil unlocking slice, the second the OP_1
locking slice. The constructor reloads the next header between
them. Both parser returns preserve the constructor's spills. -/
theorem paired_constructorExample :
    ∃ vm pair start a b c d e,
      ViaPair permissions live respond old vm pair regs memory start ∧
      CheckedTrace permissions start a ∧
      ParseRequest start.mem old (regs 27) pair entry.script 0 entry.cap 0 a ∧
      PairedReturnIn parserRAM ParserImages a (fun t => t = b ∧
        Parse.Success (child old) (btcdRV64NewEngineBase + 930) (regs 27) t ∧
        AfterParse old pair 0 start.mem t.mem) ∧
      CheckedTrace permissions b c ∧ CheckedTrace permissions c d ∧
      ParseRequest c.mem old (regs 27) (pair + 24) (regs 10) 1 (regs 12) 1 d ∧
      PairedReturnIn parserRAM ParserImages d (fun t => t = e ∧
        Parse.Success (child old) (btcdRV64NewEngineBase + 930) (regs 27) t ∧
        AfterParse old (pair + 24) 1 c.mem t.mem) := by
  have empty : ParseInput permissions live memory old (regs 27) entry.script entry.cap [] :=
    ⟨unlocking.access, unlocking.outside, unlocking.backing, unlocking.contents,
      by decide, by decide, Spend.parses_nil⟩
  have one : ParseInput permissions live memory old (regs 27) (regs 10) (regs 12) [81] :=
    ⟨locking.access, locking.outside, locking.backing, locking.contents,
      by decide, by decide, (Spend.parses_cons _ _).mpr ⟨⟨81, []⟩, [], rfl, Spend.parses_nil⟩⟩
  obtain ⟨vm, pair, ⟨pc, rs, heap⟩, path, ready⟩ :=
    enterLoop (r := regs) setup entry (.inr (by decide)) (by decide) (by decide)
      (by decide) (by decide) locking.access.guard (by rw [guard]; decide) objects
  have clear := (apart vm pair _ path).2
  obtain ⟨addr, top, g, ptr, index, _, alloc, _, unlock, lock, pairSlot, vmSlot,
    saved, kept⟩ := ready
  dsimp only at addr top g ptr index unlock lock pairSlot vmSlot saved kept
  subst pc
  have read := alloc.1.2.1
  have left : Clear old pair 24 := by
    simpa using clear.field (off := 0) (j := 24) (by decide)
  have right : Clear old (pair + 24) 24 := clear.field (by decide)
  have image := (setup.after kept).engine
  obtain ⟨a, before, req⟩ := requestParse (n := 0) (i := 0) image.1 image.2.1 image.2.2.2
    setup.write setup.aligned (by simpa using read.field 0 24 (by decide)) alloc.2.2.1
    left.1 unlock top ptr index (by decide) (by decide)
  rw [g] at req
  obtain ⟨ret, ⟨pc, mid, out⟩, trace, decoded, last, ⟨dest, stack, thread, ok, nil⟩, h⟩ :=
    paired_atConstructor empty (by decide) kept req
  dsimp only at dest stack thread ok nil h
  subst pc
  have keep := h.preserved stackClear kept
  have nextImage := (setup.after keep).engine
  obtain ⟨⟨pc, cur, heap'⟩, resumed, loc, rsp, tg, _, next, inc, _, eq⟩ :=
    advanceParse nextImage.1 nextImage.2.1 setup.read setup.aligned
      (stack.trans (child_top old)) ok h.iteration.1 h.iteration.2
      (h.spills saved).length (h.pointers pairSlot vmSlot).1
  dsimp only at loc rsp tg next inc eq
  subst pc heap'
  have align : (pair + 24).toNat % 8 = 0 :=
    (Spend.rvSlot (n := 8) read alloc.2.2.1 (by decide) (by decide) (by decide)).1
  obtain ⟨d, again, req'⟩ := requestParse (n := 1) (i := 1) nextImage.1 nextImage.2.1
    nextImage.2.2.2 setup.write setup.aligned (read.field 24 24 (by decide)) align
    right.1 (h.slice right lock) rsp next inc (by decide) (by decide)
  rw [tg, thread] at req'
  obtain ⟨ret', e, trace', decoded', last', result⟩ :=
    paired_atConstructor one (by decide) keep req'
  exact ⟨vm, pair, _, a, _, _, d, e, path, before, req,
    ⟨ret, _, trace, decoded, last, rfl, ⟨rfl, stack, thread, ok, nil⟩, h⟩,
    resumed, again, req', ret', e, trace', decoded', last', rfl, result⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.ordinaryParser
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.parserReadable
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_atConstructor
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_constructorExample

end BtcLean.Impl.ISA.RV64.SailCheck
