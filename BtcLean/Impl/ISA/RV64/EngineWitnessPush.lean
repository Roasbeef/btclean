import BtcLean.Impl.ISA.RV64.EngineWitnessPushMemory
import BtcLean.Impl.ISA.RV64.EngineWitnessZeroRun
import BtcLean.Impl.ISA.RV64.ExecutePushSpend

/-!
  # Two linked RV64 data pushes with a deterministic responder

  The direct push adds one zero byte. PUSHDATA1 then adds the true
  byte 1. MINIMALDATA is off so both encodings reach the dispatcher.
  Each main-stack item points into the original five bytes.

  Checked claims:
  * The linked parser can read both slices and every opcode field.
  * The responder supplies the constructor requests and the DropN
    conversion, keeping both occupied stack headers live.
  * The public execution agrees with scriptCheck and returns nil.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.Push

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768
open BtcLean.Impl.ISA.RV64.Execute

/-- The original guard and lookup ranges remain valid with both
linked methods loaded in the five-byte fixture. -/
theorem image : ParserImage permissions live memory old (regs 27) := by
  have h := EngineWitness.unlocking.image
  exact ⟨reload 31 rfl h.parser, reload 36 rfl h.next, h.guard, h.apart,
    by rw [guard]; decide, h.pointer, h.records, h.hits, tables⟩

/-- The selected unlocking slice is nil and the parser reads no bytes. -/
theorem unlocking : ParseInput permissions live memory old (regs 27) entry.script entry.cap [] :=
  ⟨EngineWitness.unlocking.access, EngineWitness.unlocking.outside,
    EngineWitness.unlocking.backing, by simp, by decide, by decide, parses_nil⟩

/-- The caller supplies the full locking slice and all five byte
positions select readable records, including the length and data. -/
theorem locking : ParseInput permissions live memory old (regs 27) (regs 10) (regs 12)
    PushExample.bytes := by
  have h := EngineWitness.locking
  have a := h.access
  refine ⟨⟨a.layout, a.guard, a.guardFrame, a.guardSpill, ?_, ?_, a.separate, a.barrier,
    a.flag, a.flagSpill, ?_⟩, ?_, low (by decide), script, by decide, by decide,
    PushExample.seq.parses⟩
  · exact ⟨separate (by decide) (by decide) (by decide), a.tables.2⟩
  · exact ⟨separate (by decide) (by decide) (by decide), a.spill.2⟩
  · intro i hi
    have bound : i < 5 := hi
    interval_cases i <;>
      simp only [PushExample.bytes, List.getElem_cons_zero, List.getElem_cons_succ] <;>
      exact ⟨⟨by decide, readable (by decide)⟩, ⟨by decide, readable (by decide)⟩,
        readable (by decide), ⟨by decide, readable (by decide)⟩⟩
  exact ⟨separate (by decide) (by decide) (by decide), h.outside.2⟩

/-- Every returned engine uses the original four allocation windows.
The responder keeps both occupied headers live through conversion. -/
theorem calls :
    ∀ vm pair main alt s, Returned permissions live respond old vm pair main alt regs memory
      entry.script 0 entry.cap s →
      DispatchStack permissions live old vm main ∧
      DisjointRead (dispatchBase old) 472 main (24 * 1003) ∧
      PushSequenceCalls permissions live respond memory old vm main 0x5000 (regs 27)
        (invoke s 0x5000) PushExample.tokens.length := by
  intro vm pair main alt s ret
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  exact ⟨numberStack.caller, separate (by decide) (by decide) (by decide), prior 5,
    dropLive, priorSpan (by decide), conversion _,
    fun _ t _ _ _ _ => ⟨prior 5, ZeroNop.rejectLive, conversion t⟩⟩

/-- The complete checked entry premises hold for the selected
five-byte script with verification flags off. -/
theorem machine :
    PushSequenceEntry permissions live respond memory regs old 0x5000 entry
      PushExample.bytes PushExample.tokens.length := by
  refine ⟨setup, by decide, by decide, by decide, by decide, by decide, objects, apart,
    stackClear, image, unlocking, locking, rfl, stackSetup, stackAllocations, transaction,
    by decide, ?_, reload 24 rfl (text 24 rfl (by decide +kernel)),
    reload 30 rfl (text 30 rfl (by decide +kernel)), readable (by decide), ?_, ?_,
    by decide, calls⟩
  · exact ⟨reload 27 rfl (text 27 rfl (by decide +kernel)),
      reload 28 rfl (text 28 rfl (by decide +kernel)),
      reload 26 rfl (text 26 rfl (by decide +kernel))⟩
  · exact ⟨reload 35 rfl (text 35 rfl (by decide +kernel)),
      reload 22 rfl (text 22 rfl (by decide +kernel)),
      reload 18 rfl (text 18 rfl (by decide +kernel)),
      reload 43 rfl (descriptor 43 rfl (by decide +kernel))⟩
  · exact ⟨reload 25 rfl (text 25 rfl (by decide +kernel)),
      reload 33 rfl (text 33 rfl (by decide +kernel)),
      reload 34 rfl (text 34 rfl (by decide +kernel))⟩

/-- The constructor and Execute agree with scriptCheck on the first
input of the shared transaction and the selected two-push coin. -/
theorem agrees :
    PushSequenceRun permissions live respond memory regs old entry.script entry.cap 0x5000
      PushExample.tokens.length (Script.scriptCheck PositiveExample.flags PushExample.coins
        PositiveExample.index PositiveExample.tx) :=
  Execute.returns_pushSequence PositiveExample.flags PushExample.ordered
    PushExample.selected.1 PushExample.selected.2.2 PushExample.selected.2.1
    PushExample.pk PushExample.seq (by decide) (by decide) (by decide)
    PositiveExample.allowed entry machine

/-- The final PUSHDATA1 item gives a true result, leaving the direct
push on the stack when Execute returns to the caller. -/
theorem accepted :
    PushSequenceRun permissions live respond memory regs old entry.script entry.cap 0x5000 2
      true := by
  rw [← PushExample.accepted]
  exact agrees

end BtcLean.Impl.ISA.RV64.EngineWitness.Push
