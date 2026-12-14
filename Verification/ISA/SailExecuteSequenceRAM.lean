import SailExecuteRAM
import BtcLean.Impl.ISA.RV64.EngineWitnessSequenceLimit

/-!
  # The indexed btcd caller in ordinary RV64 RAM

  The selected input pointer can occupy the last eight bytes
  before the interrupt controller. The locking script and opcode
  tables lie below that boundary. Keep the original Go responder
  and require ordinary RAM for all client data accesses.

  Checked claims:
  * The selected input, script bytes and full opcode table are readable.
  * The same constructor and responder apply through the first
    excess push with all caller links protected.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.SequenceFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live respond permissions prior priorSpan returnedPtrs)
open EngineWitness.Sequence (memory regs)
open PushFixture (ram below conversion)
open Spend (PushSequence)

set_option maxRecDepth 65536

variable {i count : Nat} {bytes : List UInt8} {tokens : List Script.Token}

open NewEngine (Setup ParseInput)
open Execute (PushSequenceEntry)

/-- The selected index addresses the caller's nil unlocking slice
through a slot in ordinary RAM. -/
def entry (valid : i < count) (fit : count ≤ 2 ^ 21) (small : bytes.length ≤ 10000) :
    Spend.Entry (DataAccess ram.readable) (memory i count bytes) old (regs i bytes 13)
      (regs i bytes 14) i count 0 :=
  Spend.SequenceFixture.entry valid fit (EngineWitness.Sequence.ordered valid fit small)
    (fun _ align hi => ⟨align, below hi⟩)

private theorem setup (h : Setup permissions live old (memory i count bytes)) :
    Setup ram live old (memory i count bytes) :=
  ⟨h.engine, h.jump, h.allocator,
    ⟨h.engineType.1, below (by decide +kernel), h.engineType.2.2⟩,
    ⟨h.pairType.1, below (by decide +kernel), h.pairType.2.2⟩,
    ⟨h.flag.1, below (by decide)⟩, h.protectedFlag, h.separate, h.disabled, h.frame,
    below (by decide), h.write, h.aligned⟩

private theorem parse {data cap : Word} {script : List UInt8}
    (h : ParseInput permissions live (memory i count bytes) old (regs i bytes 27)
      data cap script)
    (access : ∀ j (hj : j < script.length), Next.LookupAccess ram data script.length script[j]) :
    ParseInput ram live (memory i count bytes) old (regs i bytes 27) data cap script := by
  have a := h.access
  have l := a.layout
  exact ⟨⟨⟨l.parser, l.separate, below (by decide), l.write, l.aligned, l.next,
    l.away, l.spill, ⟨l.reload.1, below (by decide)⟩⟩,
    ⟨a.guard.1, below (a := 0x6010) (by decide)⟩, a.guardFrame, a.guardSpill, a.tables, a.spill,
    a.separate, ⟨a.barrier.1, below (by decide)⟩, a.flag, a.flagSpill, access⟩,
    h.outside, h.backing, h.contents, h.fits, h.limit, h.valid⟩

private theorem lookup (small : bytes.length ≤ 10000) (b : UInt8) :
    Next.LookupAccess ram 0x9000 bytes.length b := by
  have h := EngineWitness.Sequence.lookup small b
  have table : Span ram.readable btcdRV64OpcodesBase (256 * 32) := below (by decide)
  have same : b.toBitVec.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, BitVec.toNat_ofNat]
  refine ⟨⟨h.1.1, below (by decide)⟩, ⟨h.2.1.1, below (by decide)⟩,
    below ((Nat.add_le_add_left small _).trans (by decide)), h.2.2.2.1, ?_⟩
  have bound := b.toNat_lt
  rw [Tokenizer.record, same, show (32 : Word) = BitVec.ofNat 64 32 by rfl, ← BitVec.ofNat_mul]
  exact (table.field (b.toNat * 32) 32 (by omega)).field 24 8 (by decide)

/-- The ordinary-RAM caller supplies all execution conditions for
the selected script, including preservation of its occupied slots. -/
theorem machine (valid : i < count) (fit : count ≤ 2 ^ 21)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (depth : tokens.length ≤ 1003) :
    PushSequenceEntry ram live respond (memory i count bytes) (regs i bytes) old 0x5000
      (entry valid fit small) bytes tokens.length := by
  obtain ⟨env, clean, sig, minimal, witness, stack, _, _, free, parser, first, second,
    size, support, _, tx, even, images, opcode, dispatch, _, drop, checks, link, _⟩ :=
    EngineWitness.Sequence.machine valid fit seq small depth
  refine ⟨setup env, clean, sig, minimal, witness, stack, PushFixture.objects, ?_, free,
    ⟨parser.parser, parser.next, parser.guard, parser.apart, parser.room,
      parser.pointer, parser.records, parser.hits, parser.tables⟩,
    parse first (by simp), parse second (fun _ _ => lookup small _), size,
    ⟨support.jump, support.allocator,
      ⟨support.element.1, below (by decide +kernel), support.element.2.2⟩⟩,
    PushFixture.stackAllocations, ⟨below (a := 0x2000) (by decide), tx.2⟩, even,
    ⟨images.wrapper, images.loop, images.method⟩, opcode, dispatch, below (by decide),
    ⟨drop.method, drop.jump, drop.convert, ⟨drop.table.1, below (by decide +kernel),
      drop.table.2.2⟩⟩, ⟨checks.check, checks.pop, checks.nip⟩, link, ?_⟩
  · intro vm pair t run
    obtain ⟨rfl, rfl⟩ := EngineWitness.pairPtrs run
    exact ⟨EngineWitness.clear (by decide) (by decide),
      EngineWitness.clear (by decide) (by decide)⟩
  intro vm pair main alt s ret
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  have h := EngineWitness.numberStack.caller
  exact ⟨⟨below (by decide), h.write, h.aligned, h.outside, h.engine, h.item⟩,
    EngineWitness.separate (by decide) (by decide) (by decide), prior 5, EngineWitness.dropLive,
    priorSpan ((Nat.add_le_add_left (Nat.mul_le_mul_left 24 depth) _).trans (by decide)),
    conversion _,
    fun _ t _ _ _ _ => ⟨prior 5, EngineWitness.ZeroNop.rejectLive, conversion t⟩⟩

#assert_axioms BtcLean.Impl.ISA.RV64.Execute.PushSequenceEntry.toLimit
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.SequenceFixture.machine

end BtcLean.Impl.ISA.RV64.SailCheck.SequenceFixture
