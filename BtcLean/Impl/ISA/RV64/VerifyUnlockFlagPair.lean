import BtcLean.Impl.ISA.RV64.VerifyUnlockFlagFirst

/-!
  # The measured RV64 two-push return

  The verifier regains the consensus word after all stack
  allocations and copies. The two header entries remain live.

  Checked claims:
  * The concrete two-item stack has the original signature and key in order.
  * The restored verifier retains the flags and witness argument.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Tokenizer (word)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live frames range kept bounded parts)
open EngineWitness (Segment)
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {sig pk : List UInt8} {flags : Flags} {m : Memory} {empty : Bool}
  {r : Nat → Word} {s t u v : State} {tokens : List Script.Token}

variable [supplied : Core.CallerMemory (BitVec 64)]
  {signature key : Script.Token} {array ptr address : Word} {capacity : Nat}

/-- Two complete pushes give the two original stack entries at
the first return, in signature then key order. -/
theorem pair (flags : Flags) (seq : Spend.PushSequence sig [signature, key])
    (small : pk.length ≤ 10000) :
    ∃ array capacity ptr address t, Unlocked flags sig pk [signature, key] array capacity
      [(ptr, signature.data), (address, key.data)] t := by
  obtain ⟨op, tail, rfl⟩ := List.exists_cons_of_ne_nil
    (show sig ≠ [] from fun nil => by cases seq.nil_iff.mp nil)
  obtain ⟨array, capacity, items, t, h⟩ :=
    unlock flags seq (seq.pairLength.trans (by decide)) (by simp) small
  obtain ⟨⟨ptr, left⟩, rest, rfl, leftEq, next⟩ := List.map_eq_cons_iff.mp h.order
  obtain ⟨⟨address, right⟩, last, rfl, rightEq, done⟩ := List.map_eq_cons_iff.mp next
  obtain rfl := List.map_eq_nil_iff.mp done
  change left = signature.data at leftEq
  change right = key.data at rightEq
  subst left right
  exact ⟨array, capacity, ptr, address, t, h⟩

/-- The restored verifier still holds the entire consensus word
in x9 and the original witness argument in x18. The two live
slots hold the bytes of the first and second tokens. -/
theorem Unlocked.observed (h : Unlocked flags sig pk [signature, key] array capacity
    [(ptr, signature.data), (address, key.data)] t) :
    t.pc = coreRV64VerifyScriptBase + 224 ∧ t.regs 10 = 1 ∧
    t.regs 9 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
    t.regs 18 = Core.SequenceWitness.address ∧
    Core.Output.Holds t.mem array ptr (ptr + word signature.data.length) signature.data ∧
    Core.Output.Holds t.mem (array + 24) address
      (address + word key.data.length) key.data := by
  obtain ⟨pc, yes, _, cursor, regs, _⟩ := h.frame
  exact ⟨pc, yes, regs.2.2.2.2.1, cursor, h.stack.entries.head, h.stack.entries.tail.head⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
