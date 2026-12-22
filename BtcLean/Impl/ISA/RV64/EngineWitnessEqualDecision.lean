import BtcLean.Impl.ISA.RV64.EngineWitnessVerifyExit

/-!
  # The RV64 OP_EQUALVERIFY decision

  Checked claims:
  * The two scriptSig items remain after the Boolean pop.
  * A digest match returns nil to the dispatcher. A mismatch calls
    the string helper with the two mapped failure fragments.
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


/-- The tested Boolean is the one placed by this same execution.
Both original live items and the verification data are still available. -/
structure TestedEqual (m : Memory) (sig h : List UInt8) (signature key : Script.Token)
    (v s out u : State) : Prop where
  /-- The actual equality handler placed the Boolean. -/
  placed : PlacedEqual m sig h signature key v s out
  /-- PopBool consumed that result and returned the comparison bit. -/
  bit : CheckedBit s out u
  /-- All protected input data survive the checked calls. -/
  kept : Core.Heap.Preserved live old 296 m u.mem
  /-- The return code and the runtime entries are still mapped. -/
  code : EqualCode u.mem
  /-- The opcode and interface table retain the linked addresses. -/
  fields : VerifyFields u.mem
  /-- The stack again contains exactly the two unlocking items. -/
  main : SliceAt u.mem (window 0 + 288) (window 2) 2 1003
  /-- The signature slot and all its original bytes survive. -/
  first : PushItem permissions live m old (window 2) 0xc000 0 0 sig.length signature u.mem
  /-- The public key slot and all its original bytes survive. -/
  second : PushItem permissions live m old (window 2) 0xc000 1
    signature.byteSize sig.length key u.mem

/-- The verified return from the equality handler reaches the checked
Boolean decision while preserving both original unlocking slices. -/
theorem PlacedEqual.testFrom {init : Nat → Word} (done : PlacedEqual m sig h signature key v s out)
    (call : EqualCallFrom m init sig h signature key w v) (code : EqualCode v.mem)
    (fields : VerifyFields m) (guard : readLE v.mem (0x6000 + 16) 8 = 0x7000) :
    ∃ u, TestedEqual m sig h signature key v s out u := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, entry⟩, _⟩ := call
  have lower := (done.kept _ _ (low (by decide))
    (separate (by decide) (by decide) (by decide))).trans guard
  have image := code.after done.kept
  obtain ⟨u, bit⟩ := done.checkBit image lower
  have kept := entry.2.2.kept.trans (done.kept.trans bit.kept)
  exact ⟨u, done, bit, kept, image.after bit.kept, fields.after kept, bit.header done.main,
    done.first.keep bit.slots (by decide) kept, done.second.keep bit.slots (by decide) kept⟩

/-- The clear-flags path tests the Boolean above both original items. -/
theorem PlacedEqual.test (done : PlacedEqual m sig h signature key v s out)
    (call : EqualCall m i sig h signature key w v) (code : EqualCode v.mem)
    (fields : VerifyFields m) (guard : readLE v.mem (0x6000 + 16) 8 = 0x7000) :
    ∃ u, TestedEqual m sig h signature key v s out u :=
  PlacedEqual.testFrom done call code fields guard

/-- The reached branch records the digest comparison and either the
actual nil return or the actual failure message call. -/
def EqualBranch (h : List UInt8) (key : Script.Token) (u : State) : Prop :=
  (Hash160.hash160 key.data = h ∧ ∃ y, VerifyExit u y 0 0) ∨
  (Hash160.hash160 key.data ≠ h ∧ ∃ a, VerifyConcat u a)

/-- The live comparison bit determines the branch without any
hypothesis about whether the key matches. -/
theorem TestedEqual.branch (test : TestedEqual m sig h signature key v s out u) :
    EqualBranch h key u := by
  obtain ⟨cases, iff⟩ := test.placed.seen.2.2.2.2.2.2
  rcases cases with no | yes
  · have different : Hash160.hash160 key.data ≠ h := by
      intro eq
      have one := iff.mpr eq
      rw [no] at one
      contradiction
    exact .inr ⟨different, test.bit.concat no test.code test.fields⟩
  exact .inl ⟨iff.mp yes, test.bit.success test.code test.placed.saved.2.2.1 yes⟩

/-- Both branches start at the same checked caller and use the
same three primitives leading to the observed digest. -/
def EqualDecisionIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) : Prop :=
  EqualThroughIn m i sig h signature key fun v =>
    ∃ s out u, TestedEqual m sig h signature key v s out u ∧ EqualBranch h key u

/-- The same checkpoint in the original zero-filled caller. -/
def EqualDecision (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  EqualDecisionIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key

/-- All admitted primitive replies yield the checked branch determined
by the public key's HASH160 and the actual locking commitment. -/
theorem equalDecisionIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    EqualDecisionIn initial i sig h signature key := by
  apply EqualThroughIn.continueWith (equalPlacedIn valid fit unlock size ok)
  rintro w v call code guard ⟨s, out, done⟩
  obtain ⟨u, test⟩ := done.test call code (verifyFieldsIn ok) guard
  exact ⟨s, out, u, test, test.branch⟩

/-- The original caller specializes this path to its initial memory. -/
theorem equalDecision (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    EqualDecision i count sig h signature key :=
  equalDecisionIn valid fit unlock size (stock valid fit unlock size)


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
