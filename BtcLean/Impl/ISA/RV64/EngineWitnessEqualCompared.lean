import BtcLean.Impl.ISA.RV64.EngineWitnessEqualCompare

/-!
  # The selected key-hash comparison through runtime.memequal

  Checked claims:
  * Both unequal and matching digests reach the checked comparison
    return at opcodeEqual +108 with exactly two earlier items left.
  * The returned bit agrees with the Lean HASH160 equality for
    every admitted choice of primitive scratch memory.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}


/-- The original selected caller reaches the linked comparison
result with the same three earlier primitive responses. -/
def ComparisonIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) : Prop :=
  EqualThroughIn m i sig h signature key fun v => ∃ t, Compared h key v t

/-- The same checkpoint in the original zero-filled caller. -/
def Comparison (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  ComparisonIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key

/-- Two successful stack removals and the actual twenty-byte
comparison yield the bit for the selected key and commitment. -/
theorem equalComparedIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ComparisonIn initial i sig h signature key := by
  apply EqualThroughIn.continueWith (equalLoadedIn valid fit unlock size ok)
  intro w v call code guard _
  obtain ⟨t, first⟩ := call.commitment code guard
  obtain ⟨out, second⟩ := first.digest call code guard
  exact second.compare call.2.2.2.2.1 code

/-- The original caller specializes this path to its initial memory. -/
theorem equalCompared (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    Comparison i count sig h signature key :=
  equalComparedIn valid fit unlock size (stock valid fit unlock size)


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
