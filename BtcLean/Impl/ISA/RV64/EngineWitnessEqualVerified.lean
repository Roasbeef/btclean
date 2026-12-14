import BtcLean.Impl.ISA.RV64.EngineWitnessVerifyResult

/-!
  # RV64 P2PKH through both OP_EQUALVERIFY returns

  Checked claims:
  * The checked execution returns nil precisely on a digest match.
  * On mismatch it returns error 21 with the exact failure message.
  * Both branches return to dispatch with the two scriptSig items.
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

variable {y : State}

variable {stringScratch boxScratch : Memory}

/-- The checked handler returns from the actual test. Its caller
still has both unlocking entries, including their original bytes. -/
structure VerifiedEqual (m : Memory) (sig h : List UInt8) (signature key : Script.Token)
    (v s out u y : State) (stringScratch boxScratch : Memory) : Prop where
  /-- The checked caller reached the test. -/
  test : TestedEqual m sig h signature key v s out u
  /-- The return path is selected by the actual digest comparison. -/
  result : VerifyResult stringScratch boxScratch h key u y
  /-- Protected inputs outside the original frame are unchanged. -/
  kept : Core.Heap.Preserved live old 296 m y.mem
  /-- The same two items remain on the main stack. -/
  main : SliceAt y.mem (window 0 + 288) (window 2) 2 1003
  /-- The first item is still the original signature slice. -/
  first : PushItem permissions live m old (window 2) 0xc000 0 0 sig.length signature y.mem
  /-- The second item is still the original public key slice. -/
  second : PushItem permissions live m old (window 2) 0xc000 1
    signature.byteSize sig.length key y.mem

/-- The helper returns through the original dispatcher frame with
both scriptSig items intact. -/
theorem TestedEqual.finish (test : TestedEqual m sig h signature key v s out u)
    (branch : EqualBranch h key u) (stringScratch boxScratch : Memory) :
    ∃ y, VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch := by
  obtain ⟨y, result⟩ := test.result stringScratch boxScratch branch
  have kept : Core.Heap.Preserved live old 296 m y.mem :=
    test.kept.trans (fun _ _ held gap =>
      result.read (outside (by decide) (by decide) held gap)
        (outside (by decide) (by decide) held gap)
        (outside (by decide) (by decide) held gap)
        ((equalWindow 5 (by decide) 24 (by decide)).apart held)
        ((equalWindow 6 (by decide) 21 (by decide)).apart held))
  refine ⟨y, test, result, kept, ?_, test.first.keep result.slots (by decide) kept,
    test.second.keep result.slots (by decide) kept⟩
  refine ⟨(result.read ?_ ?_ ?_ ?_ ?_).trans test.main.1,
    (result.read ?_ ?_ ?_ ?_ ?_).trans test.main.2.1,
    (result.read ?_ ?_ ?_ ?_ ?_).trans test.main.2.2⟩
  all_goals apply separate <;> decide

/-- The path through the handler returns in the same execution
that obtained the three cryptographic replies. Both runtime calls on
failure allow independent arbitrary scratch bytes. -/
def EqualVerifiedIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) : Prop :=
  EqualThroughIn m i sig h signature key fun v =>
    ∃ s out u, ∀ stringScratch boxScratch : Memory,
      ∃ y, VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch

/-- The same checkpoint in the original zero-filled caller. -/
def EqualVerified (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  EqualVerifiedIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key

/-- The two unlocking pushes and the given locking hash determine
the handler's nil or typed error return at dispatch +1632. -/
theorem equalVerifiedIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    EqualVerifiedIn initial i sig h signature key := by
  apply EqualThroughIn.continueWith (equalDecisionIn valid fit unlock size ok)
  rintro _ _ _ _ _ ⟨s, out, u, test, branch⟩
  exact ⟨s, out, u, test.finish branch⟩

/-- The original caller specializes this path to its initial memory. -/
theorem equalVerified (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    EqualVerified i count sig h signature key :=
  equalVerifiedIn valid fit unlock size (stock valid fit unlock size)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
