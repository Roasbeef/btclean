import SailExecuteKeyBooleanCall

/-!
  # The exact RV64 Boolean slice

  A false result is a nil slice. A true result points to the
  fresh byte set by the caller. Both representations satisfy the
  ordinary-RAM read and frame conditions of the linked PopBool.

  Checked claims:
  * The measured header addresses exactly the empty or singleton
    byte representation selected by the comparison.
  * Script's own Boolean conversion recovers the original bit.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open PushFixture (ram below)
open EngineWitness (separate)
open NewEngine (SliceAt)
open EngineWitness.KeyHash (truePointer PlacedEqual checkSP checkPopSP)

set_option maxRecDepth 65536

variable {m : Memory} {sig h : List UInt8} {signature key : Script.Token} {s v out : State}

/-- The only two payloads produced by the equality opcode. -/
def booleanBytes (bit : Word) : List UInt8 := if bit = 1 then [1] else []

/-- The original comparison bit determines the exact address,
length, capacity and readable payload of the published slice. -/
theorem booleanInput (done : PlacedEqual m sig h signature key v s out) :
    let data := truePointer (s.regs 10)
    let bytes := booleanBytes (s.regs 10)
    SliceAt out.mem (StackPush.slot (EngineWitness.window 2) 2)
      data (word bytes.length) (s.regs 10) ∧
    Span ram.readable data bytes.length ∧ bytes.length < 2 ^ 63 ∧
    DisjointRead checkPopSP 160 data bytes.length ∧
    DisjointRead (EngineWitness.window 0 + 288 + 8) 8 data bytes.length ∧
    DisjointRead checkSP 104 data bytes.length ∧
    (∀ j (hj : j < bytes.length), out.mem (data + word j) = bytes[j].toBitVec) ∧
    (if Script.castToBool bytes then (1 : Word) else 0) = s.regs 10 := by
  have slice := done.result
  rcases done.seen.2.2.2.2.2.2.1 with no | yes
  · rw [no] at slice ⊢
    refine ⟨slice, below (by decide), by decide, ?_, ?_, ?_, ?_, rfl⟩
    · exact separate (by decide) (by decide) (by decide)
    · exact separate (by decide) (by decide) (by decide)
    · exact separate (by decide) (by decide) (by decide)
    · intro j hj
      exact absurd hj (Nat.not_lt_zero _)
  rw [yes] at slice ⊢
  refine ⟨slice, heapRead (by decide) (by decide), by decide, ?_, ?_, ?_, ?_, rfl⟩
  · exact separate (by decide) (by decide) (by decide)
  · exact separate (by decide) (by decide) (by decide)
  · exact separate (by decide) (by decide) (by decide)
  intro j hj
  have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
  subst j
  exact done.value yes

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.booleanInput

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
