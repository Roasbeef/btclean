import BtcLean.Impl.ISA.RV64.VerifyPairExampleAllocate

/-!
  # The two stack allocation paths for the RV64 example

  The first copy starts with an empty stack and the second starts
  with one full slot. The responder returns the two distinct array
  allocations and tags them before the one-byte requests.

  Checked claims:
  * The initial insertion gets its own 24-byte array and data byte.
  * The second read keeps its one-byte buffer.
  * The next insertion gets a separate 48-byte array and data byte.
-/

namespace BtcLean.Impl.ISA.RV64.VerifyPairExample

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (interval separate Segment)
open Verify
open VerifyWitness (sp low fill away)

set_option maxRecDepth 16384

open Eval.Payload (withBuffer)
open StackCopy (beforeMove bothArrays)
open VerifyWitness (allocate)

variable {s t : State} {buf fresh ptr dest array address : Word}

/-- After the first read the reached stack requests each get
fresh storage disjoint from the reader. -/
theorem initial (s : State) :
    Eval.Payload.Allocations permissions live respond coreRV64EvalScriptBase (child sp) 1 s := by
  intro buf start read _ _
  obtain rfl := readerAddress read
  constructor
  · intro call _ pc _ _ stack _ link arg
    exact ⟨reserve call 0x5600, headerReply pc stack link arg (.inl rfl),
      reserved _ _ (by unfold withBuffer live tag; decide), headerSpace⟩
  intro fresh back call path _ trace pc _ _ stack _ link arg _ _
  obtain ⟨addr, mark⟩ := headerAddress path (.inl rfl)
  subst fresh
  exact ⟨allocate call 0x5800, dataReply pc stack link arg ((tagFrame trace).trans mark) (.inl rfl),
    allocated .., firstSpace⟩

/-- The second reader reuses the original allocation and the
first stack slot retains its independent one-byte buffer. -/
theorem firstAddresses
    (h : Eval.Payload.ReachedAppend permissions live respond coreRV64EvalScriptBase 0x5300
      (child sp) buf fresh ptr dest 1 1 s t) :
    buf = 0x5000 ∧ fresh = 0x5600 ∧ ptr = 0x5800 ∧ dest = 0x5000 := by
  obtain ⟨_, _, _, _, read, ⟨_, _, ⟨_, ⟨_, header, one⟩, _⟩, _⟩, _, _, _, _, _, _, _, last⟩ := h
  obtain ⟨slot, mark⟩ := headerAddress header (.inl rfl)
  have data := dataAddress mark (.inl rfl) one
  have source := readerAddress read
  rw [Eval.Payload.SecondPath, ite_eq_left (by decide)] at last
  exact ⟨source, slot, data, last.1.trans source⟩

/-- The larger array response records the new size without changing
the live payload, old header or reader. -/
theorem larger (s : State) :
    StackCopy.GrowRuntime permissions (beforeMove buffers 0x5600 1) respond
      coreRV64StackCopyBase (child sp + -112) 1 s := by
  intro call _ pc _ _ stack _ link arg
  exact ⟨reserve call 0x9400, headerReply pc stack link arg (.inr rfl),
    reserved _ _ (by unfold beforeMove buffers Eval.Payload.appending withBuffer live tag; decide),
    largerSpace⟩

/-- The second payload response preserves both arrays and the
earlier data allocations. -/
theorem lastData (s : State) :
    StackCopy.GrowDataRuntime permissions buffers respond coreRV64StackCopyBase
      (child sp + -112) 0x5600 1 1 s := by
  intro array back call path _ trace pc _ _ stack _ link arg _ _
  obtain ⟨addr, mark⟩ := headerAddress path (.inr rfl)
  subst array
  exact ⟨allocate call 0x9600, dataReply pc stack link arg ((tagFrame trace).trans mark) (.inr rfl),
    allocated .., secondSpace⟩

end BtcLean.Impl.ISA.RV64.VerifyPairExample
