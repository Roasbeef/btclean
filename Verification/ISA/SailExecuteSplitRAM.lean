import SailExecuteSequenceRAM
import SailExecuteReturnText
import BtcLean.Impl.ISA.RV64.EngineWitnessSplit

/-!
  # Both btcd script slices in ordinary RV64 RAM

  The node reads the locking script in registers and the unlocking
  slice through the selected input slot. Both fit below the interrupt
  controller, as do all 256 possible opcode records.

  Checked claims:
  * Both parser calls and the constructor use only ordinary RAM.
  * The reached conversions preserve the array and the occupied slots.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.SplitFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live respond prior priorSpan returnedPtrs)
open EngineWitness.Split (memory regs)
open PushFixture (ram below conversion)
open Spend (PushSequence)
open SequenceFixture (setupRAM parseRAM lookupRAM)

set_option maxRecDepth 65536

variable {i count : Nat} {sig pk : List UInt8} {first second : Script.Token}

/-- The original selected slot and scriptSig header are accessible
under the restricted data permissions. -/
def entry (valid : i < count) (fit : count ≤ 2 ^ 21)
    (sigSmall : sig.length ≤ 10000) (pkSmall : pk.length ≤ 10000) :
    Spend.Entry (DataAccess ram.readable) (memory i count sig pk) old (regs i pk 13)
      (regs i pk 14) i count sig.length :=
  Spend.SplitFixture.entry valid fit (EngineWitness.Split.ordered valid fit sigSmall pkSmall)
    (fun _ align hi => ⟨align, below hi⟩)

/-- Restrict a split caller to ordinary RAM with the same scriptSig
pointer and capacity. The argument can include extra helper symbols. -/
theorem toRAM {m : Memory}
    {src : Spend.Entry (DataAccess EngineWitness.permissions.readable) m old
      (regs i pk 13) (regs i pk 14) i count sig.length}
    {dst : Spend.Entry (DataAccess ram.readable) m old (regs i pk 13)
      (regs i pk 14) i count sig.length}
    (sigSmall : sig.length ≤ 10000) (pkSmall : pk.length ≤ 10000)
    (input : Execute.SplitPushEntry EngineWitness.permissions live respond m (regs i pk)
      old 0x5000 src sig pk)
    (addr : src.script = 0xc000) (same : dst.script = src.script) (cap : dst.cap = src.cap) :
    Execute.SplitPushEntry ram live respond m (regs i pk) old 0x5000 dst sig pk := by
  obtain ⟨_, env, zero, stack, _, _, free, parser, first, second, size, support, _, tx, even,
    images, opcode, dispatch, _, drop, checks, link, _⟩ := input
  refine ⟨rfl, setupRAM env, zero, stack, PushFixture.objects, ?_, free,
    ⟨parser.parser, parser.next, parser.guard, parser.apart, parser.room,
      parser.pointer, parser.records, parser.hits, parser.tables⟩,
    ?_,
    parseRAM second (fun _ _ => lookupRAM (data := 0x9000) pkSmall
      ((Nat.add_le_add_left pkSmall _).trans (by decide)) _), size,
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
  · rw [same, cap, addr]
    rw [addr] at first
    exact parseRAM first (fun _ _ => lookupRAM sigSmall
      ((Nat.add_le_add_left sigSmall _).trans (by decide)) _)
  intro vm pair main alt s ret
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  have h := EngineWitness.numberStack.caller
  exact ⟨EngineWitness.separate (by decide) (by decide) (by decide),
    ⟨below (by decide), h.write, h.aligned, h.outside, h.engine, h.item⟩,
    EngineWitness.separate (by decide) (by decide) (by decide), prior 5, EngineWitness.dropLive,
    priorSpan (by decide), conversion _, fun u _ _ _ _ =>
      ⟨prior 5, EngineWitness.dropLive, priorSpan (by decide), conversion u,
        fun _ t _ _ _ _ => ⟨prior 5, EngineWitness.ZeroNop.rejectLive, conversion t⟩⟩⟩

/-- The four allocations and both parser inputs keep the selected bytes.
The same conversion service is available again at the locking Step. -/
theorem machine (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [first]) (lock : PushSequence pk [second])
    (sigSmall : sig.length ≤ 10000) (pkSmall : pk.length ≤ 10000) :
    Execute.SplitPushEntry ram live respond (memory i count sig pk) (regs i pk) old 0x5000
      (entry valid fit sigSmall pkSmall) sig pk :=
  toRAM sigSmall pkSmall (EngineWitness.Split.machine valid fit unlock lock sigSmall pkSmall)
    rfl rfl rfl

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.SplitFixture.toRAM
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.SplitFixture.machine

end BtcLean.Impl.ISA.RV64.SailCheck.SplitFixture
