import BtcLean.Impl.ISA.RV64.VerifySequencePoolReader

/-!
  # Stack service addresses at the linked allocation sites

  The header request identifies the capacity in entries and the
  current occupied depth, including the first request of 24 bytes.
  Payload allocation advances the resulting private depth once.

  Checked claims:
  * A reached header allocation fixes its address and the private index.
  * Both payload sites allocate from that index and advance it.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequencePool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems)

open SequencePool
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.EvalImages
open VerifyWitness (allocate)
open Eval.Numeric (ViaNew)

variable {keep live : Word → Prop} {s t u : State} {top ptr link : Word}
  {d n count cap : Nat}

/-- A request for a stack array records half the new capacity. -/
theorem headerReply (pc : s.pc = coreRV64OperatorNewBase)
    (ra : s.regs 1 = coreRV64StackCopyBase + 446)
    (arg : s.regs 10 = word (24 * count)) (bound : count ≤ 2000) :
    respond s = some (give s (headers count) (count / 2)) := by
  rw [atNew pc, allocation, ra, arg]
  rw [ite_eq_right (by decide), ite_eq_left rfl, sizeWord (by omega),
    show 24 * count / 24 = count by omega, show 24 * count / 48 = count / 2 by omega]

/-- After the array request the checked continuation preserves the recorded depth. -/
theorem headerAddress (h : ViaNew permissions keep respond coreRV64OperatorNewBase
    (coreRV64StackCopyBase + 446) top (word (24 * count)) ptr s t) (bound : count ≤ 2000) :
    ptr = headers count ∧ index t.mem = count / 2 := by
  obtain ⟨call, back, _, pc, _, _, _, ra, arg, reply, _, out, tail⟩ := h
  rw [headerReply pc ra arg bound] at reply
  cases Option.some.inj reply
  exact ⟨out.symm, (unchanged tail).trans (given _ _ (by omega))⟩

/-- Both stack insertion paths allocate their payload at the recorded depth. -/
theorem dataReply (pc : s.pc = coreRV64OperatorNewBase)
    (ra : s.regs 1 = coreRV64StackCopyBase + 152 ∨ s.regs 1 = coreRV64EvalScriptBase + 1214)
    (mark : index s.mem = d) :
    respond s = some (give s (payload d) (d + 1)) := by
  rw [atNew pc, allocation, mark]
  rcases ra with ra | ra <;> rw [ra] <;> rfl

/-- The payload and advanced index are determined throughout the
checked continuation by the index before the allocation call. -/
theorem dataAddress (h : ViaNew permissions keep respond coreRV64OperatorNewBase
    link top (word n) ptr s t)
    (site : link = coreRV64StackCopyBase + 152 ∨ link = coreRV64EvalScriptBase + 1214)
    (mark : index s.mem = d) (bound : d ≤ 1000) :
    ptr = payload d ∧ index t.mem = d + 1 := by
  obtain ⟨call, back, path, pc, _, _, _, ra, _, reply, _, out, tail⟩ := h
  rw [dataReply pc (ra ▸ site) ((unchanged path).trans mark)] at reply
  cases Option.some.inj reply
  exact ⟨out.symm, (unchanged tail).trans (given _ _ (by omega))⟩

end BtcLean.Impl.ISA.RV64.VerifySequencePool
