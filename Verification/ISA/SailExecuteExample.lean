import SailExecuteRAM

/-!
  # Two linked pushes in ordinary RV64 Sail memory

  Use input zero and the five-byte locking script from the existing
  two-push fixture. The added restriction on data addresses preserves
  every linked method, table access and runtime call.

  Checked claims:
  * The full two-push entry holds with data confined to ordinary RAM.
  * The returned engine pushes the direct zero and the PUSHDATA1 one.
    Both payloads are present at the final depth-check entry.
  * Every Execute instruction through that checkpoint retires in Sail.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

namespace PushFixture

open EngineWitness (old live respond permissions Before initial engineReply pairReply
  mainReply altReply resumes enginePtr mainPtr pairPtrs returnedPtrs separate prior priorSpan)
open NewEngine (Objects Allocated StackAllocations roots StackSetup Setup ParserImage
  ParseInput Transaction Returned)
open Execute (PushSequenceEntry invoke DispatchStack dispatchBase)
open EngineWitness.Push (regs memory)
open Spend

/-- The original three-input transaction selects input zero with a nil scriptSig. -/
def entry : Spend.Entry (DataAccess ram.readable) memory old (regs 13) (regs 14) 0 3 0 :=
  PushExample.entry EngineWitness.Push.ordered
    (fun _ align fit => ⟨align, below (fit.trans (by decide))⟩)

private theorem setup : Setup ram live old memory := by
  have h := EngineWitness.Push.setup
  exact ⟨h.engine, h.jump, h.allocator,
    ⟨h.engineType.1, below (by decide +kernel), h.engineType.2.2⟩,
    ⟨h.pairType.1, below (by decide +kernel), h.pairType.2.2⟩,
    ⟨h.flag.1, below (by decide)⟩, h.protectedFlag, h.separate, h.disabled, h.frame,
    below (by decide), h.write, h.aligned⟩

private theorem parse {data cap : Word} {bytes : List UInt8}
    (h : ParseInput permissions live memory old (regs 27) data cap bytes)
    (access : ∀ i (hi : i < bytes.length), Next.LookupAccess ram data bytes.length bytes[i]) :
    ParseInput ram live memory old (regs 27) data cap bytes := by
  have a := h.access
  have l := a.layout
  exact ⟨⟨⟨l.parser, l.separate, below (by decide), l.write, l.aligned, l.next,
    l.away, l.spill, ⟨l.reload.1, below (by decide)⟩⟩,
    ⟨a.guard.1, below (by decide)⟩, a.guardFrame, a.guardSpill, a.tables, a.spill,
    a.separate, setup.flag, a.flag, a.flagSpill, access⟩,
    h.outside, h.backing, h.contents, h.fits, h.limit, h.valid⟩

/-- All entry assumptions hold, including the original responder at
the reached allocation and conversion requests. -/
theorem machine : PushSequenceEntry ram live respond memory regs old 0x5000 entry
    PushExample.bytes PushExample.tokens.length := by
  obtain ⟨_, clean, sig, minimal, witness, stack, _, _, free, parser, first, second,
    size, support, _, tx, even, images, opcode, dispatch, _, drop, checks, link, _⟩ :=
    EngineWitness.Push.machine
  refine ⟨setup, clean, sig, minimal, witness, stack, objects, ?_, free,
    ⟨parser.parser, parser.next, parser.guard, parser.apart, parser.room,
      parser.pointer, parser.records, parser.hits, parser.tables⟩,
    parse first ?_, parse second ?_, size,
    ⟨support.jump, support.allocator,
      ⟨support.element.1, below (by decide +kernel), support.element.2.2⟩⟩,
    stackAllocations, ⟨below (by decide), tx.2⟩, even,
    ⟨images.wrapper, images.loop, images.method⟩, opcode, dispatch, below (by decide),
    ⟨drop.method, drop.jump, drop.convert, ⟨drop.table.1, below (by decide +kernel),
      drop.table.2.2⟩⟩, ⟨checks.check, checks.pop, checks.nip⟩, link, ?_⟩
  · intro vm pair t run
    obtain ⟨rfl, rfl⟩ := pairPtrs run
    exact ⟨EngineWitness.clear (by decide) (by decide),
      EngineWitness.clear (by decide) (by decide)⟩
  · intro i hi
    simp at hi
  · intro i hi
    have bound : i < 5 := hi
    interval_cases i <;>
      simp only [PushExample.bytes, List.getElem_cons_zero, List.getElem_cons_succ] <;>
      exact ⟨⟨by decide, below (by decide)⟩, ⟨by decide, below (by decide)⟩,
        below (by decide), ⟨by decide, below (by decide)⟩⟩
  · intro vm pair main alt s ret
    obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
    have h := EngineWitness.numberStack.caller
    exact ⟨⟨below (by decide), h.write, h.aligned, h.outside, h.engine, h.item⟩,
      separate (by decide) (by decide) (by decide), prior 5, EngineWitness.dropLive,
      priorSpan (by decide), conversion _,
      fun _ t _ _ _ _ => ⟨prior 5, EngineWitness.ZeroNop.rejectLive, conversion t⟩⟩

/-- Starting with the concrete constructor and its replies, the two
pushes agree instruction by instruction with Sail. The final check
sees both slice headers, capacities and original input bytes. -/
theorem paired :
    ∃ s t, Returned ram live respond old (EngineWitness.window 0) (EngineWitness.window 1)
      (EngineWitness.window 2) (EngineWitness.window 3) regs memory entry.script 0 entry.cap s ∧
      PairedPush ram live memory regs old (EngineWitness.window 0) (EngineWitness.window 2)
        0x5000 PushExample.bytes PushExample.tokens s t ∧
      NewEngine.SliceAt t.mem (EngineWitness.window 2) 0x1001 1 4 ∧ t.mem 0x1001 = 0 ∧
      NewEngine.SliceAt t.mem (EngineWitness.window 2 + 24) 0x1004 1 1 ∧ t.mem 0x1004 = 1 := by
  obtain ⟨_, _, _, _, s, t, ret, path⟩ :=
    paired_executePushSequence ordinary PushExample.seq (by decide) (by decide)
      (by decide) entry machine
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  have direct := path.2.2.1 0 (by decide)
  have prefixed := path.2.2.1 1 (by decide)
  exact ⟨s, t, ret, path, direct.1, direct.2.1 0 (by decide),
    prefixed.1, prefixed.2.1 0 (by decide)⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.PushFixture.machine
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.PushFixture.paired

end PushFixture

end BtcLean.Impl.ISA.RV64.SailCheck
