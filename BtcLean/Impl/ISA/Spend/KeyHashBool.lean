import BtcLean.Impl.ISA.RV64.EngineWitnessEqualPlaced
import BtcLean.Impl.ISA.X86.EngineWitnessEqualPlaced
import BtcLean.Script.Interpreter.Operations

/-!
  # The two btcd Boolean results in their actual stack slots

  Read the third slice's pointer and length in the reached memory.
  The first two items are still the input signature and public key.
  The true branch allocates a byte. The false branch uses a nil slice.

  Checked claims:
  * The two physical encodings read back as Script's Boolean encoding.
  * Both reached callers encode precisely the key-hash comparison.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open Tokenizer (word)
open RV64.EngineWitness (window)
open RV64.NewEngine (SliceAt)

variable {sig hash : List UInt8} {signature key : Token} {m : Memory}

/-- Read the actual third item using its pointer and length. -/
def comparisonBytes (m : Memory) : List UInt8 :=
  let a := StackPush.slot (window 2) 2
  ShaReply.argument m (readLE m (a + 0) 8) (readLE m (a + 8) 8)

/-- A nil slice reads as false and the one-byte allocation
holding one reads as true under the Script Boolean convention. -/
theorem comparisonBytes_eq {p n : Word} {bit : Bool}
    (slice : SliceAt m (StackPush.slot (window 2) 2) p n n)
    (length : n = if bit then 1 else 0)
    (one : bit = true → m p = 1) :
    comparisonBytes m = Interpreter.encodeBool bit := by
  unfold comparisonBytes
  dsimp only
  rw [slice.1, slice.2.1, length]
  cases bit
  · exact ShaReply.reads (bytes := []) rfl (by decide) (by simp)
  refine ShaReply.reads (bytes := [1]) rfl (by decide) ?_
  intro j hj
  have h : j = 0 := by simp at hj; omega
  subst j
  simpa [word] using one rfl

/-- The RV64 caller returns a third slice equal to the Script
encoding of the selected key-hash match. -/
theorem rvBool {v s out : State}
    (placed : RV64.EngineWitness.KeyHash.PlacedEqual m sig hash signature key v s out) :
    comparisonBytes out.mem =
      Interpreter.encodeBool (decide (Hash160.hash160 key.data = hash)) := by
  obtain ⟨_, _, _, _, _, _, bits, iff⟩ := placed.seen
  apply comparisonBytes_eq placed.result
  · split <;> rename_i h
    · exact iff.mpr (of_decide_eq_true h)
    rcases bits with zero | one
    · exact zero
    exact False.elim (h (decide_eq_true (iff.mp one)))
  intro h
  have bit := iff.mpr (of_decide_eq_true h)
  rw [RV64.EngineWitness.KeyHash.truePointer, ite_eq_left bit]
  exact placed.value bit

/-- The x86-64 caller returns the very same Script encoding,
with the byte read from the actual allocation on a match. -/
theorem xBool {s t out : X86.State}
    (placed : X86.EngineWitness.KeyHash.EqualityResult m sig hash signature key s t out) :
    comparisonBytes out.mem =
      Interpreter.encodeBool (decide (Hash160.hash160 key.data = hash)) := by
  have stack := placed.2.2.1
  apply comparisonBytes_eq stack.top rfl
  intro h
  rw [X86.EngineWitness.KeyHash.boolPtr, ite_eq_left h]
  exact stack.one h

end BtcLean.Impl.ISA.Spend.KeyHashFixture
