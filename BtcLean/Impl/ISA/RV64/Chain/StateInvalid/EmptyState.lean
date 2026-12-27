import BtcLean.Impl.ISA.RV64.Chain.Since
import BtcLean.Impl.ISA.RV64.Chain.StateInvalid.FreshState

/-!
# A state object that the caller has just built

`ConnectBlock` builds a `TxValidationState` for each transaction, hands it to a check, and destroys
it afterwards. The destructor reads the lengths of the two texts.

Checked claims:

* `EmptyState.built`: the words that a constructor stores make the object empty.
* `EmptyState.copied`: the object stays empty when its bytes do.
* `EmptyState.texts`: it has two empty strings without blocks on the heap.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {a : Word} {m heap : Memory}

/-- The state object at `a` has no verdict, and the lengths of its texts are zero. -/
structure EmptyState (p : Permissions) (H : Heap (Data p)) (a : Word) (m : Memory) : Prop where
  /-- There is no verdict. -/
  fresh : FreshState p H a m
  /-- The length of the reason. -/
  first : readLE m (a + 16#64) 8 = 0#64
  /-- The length of the message. -/
  second : readLE m (a + 48#64) 8 = 0#64

/-- The words that a constructor stores make the object empty. The first word holds the mode and the
result. -/
theorem EmptyState.built (object : Owned p.readable p.writable 8 (a, 72)) (taken : H.Owned m a 72)
    (word : readLE m a 8 = 0#64) (reason : readLE m (a + 8#64) 8 = a + 24#64)
    (message : readLE m (a + 40#64) 8 = a + 56#64) (first : readLE m (a + 16#64) 8 = 0#64)
    (second : readLE m (a + 48#64) 8 = 0#64) : EmptyState p H a m := by
  refine ⟨⟨object, taken, ?_, reason, message⟩, first, second⟩
  simp only [readLE] at word ⊢
  bv_decide

/-- The object stays empty when its bytes do. -/
theorem EmptyState.copied (h : EmptyState p H a m) (same : Copy m heap a a 72)
    (own : H.Owned heap a 72) : EmptyState p H a heap := by
  obtain ⟨⟨object, taken, mode, reason, message⟩, first, second⟩ := h
  exact ⟨⟨object, own, by rv_fact, by rv_fact, by rv_fact⟩, by rv_fact, by rv_fact⟩

/-- Both texts are inside the object. -/
theorem EmptyState.texts (h : EmptyState p H a m) :
    StringAt p H (a + 8#64) 0 [] m ∧ StringAt p H (a + 40#64) 0 [] m := by
  obtain ⟨⟨object, taken, mode, reason, message⟩, first, second⟩ := h
  have one : a + 24#64 = a + 8#64 + 16#64 := (BitVec.add_assoc a 8#64 16#64).symm
  have two : a + 56#64 = a + 40#64 + 16#64 := (BitVec.add_assoc a 40#64 16#64).symm
  exact ⟨⟨by rv_fact, _, reason, .inl ⟨rfl, by decide, one⟩⟩,
    by rv_fact, _, message, .inl ⟨rfl, by decide, two⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
