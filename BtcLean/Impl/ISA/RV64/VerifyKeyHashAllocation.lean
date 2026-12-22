import BtcLean.Impl.ISA.RV64.VerifyKeyHashServices

/-!
  # The RV64 Core digest allocation pool

  The key copy occupies the third payload slot. Its temporary
  was released before OP_HASH160, so the reader pool is free.

  Checked claims:
  * The checked growth calls identify the array and copied key.
  * The 20-byte allocation is disjoint from the live caller,
    all four header slots and all three payloads.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequencePool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (Items)
open SequencePool
open Eval.Payload.Sequence (protect)

variable {sp old src array addr : Word} {s w : State} {live : Word → Prop}
  {items : Items} {bytes : List UInt8}

/-- The checked growth requests fix the destination array and copied key
independently of the verifier's other live allocations. -/
theorem hashLayout (pair : items.length = 2)
    (step : Eval.Dup.Step permissions live respond coreRV64EvalScriptBase 0x5300 sp
      old src array addr items bytes s w) :
    array = headers (2 * items.length) ∧ addr = payload items.length := by
  obtain ⟨_, _, _, _, _, ⟨_, _, _, load, _⟩, _⟩ := step
  obtain ⟨_, _, ⟨_, header, data⟩, _⟩ := load
  obtain ⟨arrayEq, depth⟩ := largerAddress header (by omega)
  obtain ⟨addrEq, _⟩ := dataAddress data (.inl rfl) depth (by omega)
  exact ⟨arrayEq, addrEq⟩

/-- The array and third payload come from the reached growth
calls. The new digest buffer is fresh for the full live stack. -/
theorem hashFresh (early : Earlier live items) (pair : items.length = 2)
    (bound : bytes.length ≤ 520)
    (step : Eval.Dup.Step permissions live respond coreRV64EvalScriptBase 0x5300 sp
      old src array addr items bytes s w) :
    Heap.Fresh (protect live (items ++ [(addr, bytes)]) array 4)
      permissions.readable permissions.writable 0 0 (reader 20) 20 := by
  obtain ⟨arrayEq, addrEq⟩ := hashLayout pair step
  rw [arrayEq, addrEq]
  have next := early.append (by omega) bound
  have keep := next.belowReader (count := 2 * items.length)
    (by simp [pair]) (by omega)
  rw [pair] at keep ⊢
  exact reader_fresh access keep (by decide : 0 ≤ 520) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.VerifySequencePool
