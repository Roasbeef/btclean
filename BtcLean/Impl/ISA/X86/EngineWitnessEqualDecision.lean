import BtcLean.Impl.ISA.X86.EngineWitnessVerifyExit

/-!
  # The x86-64 OP_EQUALVERIFY decision

  Checked claims:
  * A matching digest returns nil to the opcode dispatcher.
  * A mismatch calls concatstring2 on the exact opcode name
    and suffix before any string generation or error conversion.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)


variable {u s t : State}

/-- Verification either returns success through both handlers or
supplies both strings to the actual failure-message call. -/
def EqualBranch (h : List UInt8) (key : Script.Token) (u : State) : Prop :=
  (Hash160.hash160 key.data = h ∧ ∃ y, VerifyExit u y 0 0) ∨
  (Hash160.hash160 key.data ≠ h ∧ ∃ a, VerifyConcat u a)

/-- Both alternatives use the Boolean consumed by this invocation. -/
theorem TestedEqual.branch (test : TestedEqual m sig h signature key s t v u)
    (code : EqualCode m) (fields : VerifyFields m) : EqualBranch h key u := by
  have image := code.after test.kept
  by_cases hit : Hash160.hash160 key.data = h
  · exact .inl ⟨hit, test.success hit image⟩
  exact .inr ⟨hit, test.concat hit image (fields.after test.kept)⟩

/-- Each continuation consumes the exact two-script caller whose
Boolean was popped. All earlier primitive choices remain in scope. -/
def EqualThrough (i count : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (post : State → Prop) : Prop :=
  let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
  EqualReady i count sig h signature key fun _ z =>
    ∃ s t v u, EqualCall m sig h signature key z s ∧
      TestedEqual m sig h signature key s t v u ∧ post u

/-- Postconditions may be strengthened at the same tested state
while retaining the complete checked call path. -/
theorem EqualThrough.continueWith {post next : State → Prop}
    (path : EqualThrough i count sig h signature key post)
    (step : ∀ z s t v u,
      let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
      EqualCall m sig h signature key z s → TestedEqual m sig h signature key s t v u →
        post u → next u) :
    EqualThrough i count sig h signature key next := by
  apply HashThrough.continueWith path
  rintro _ _ _ _ ⟨origin, t, v, out, z, back, kept, via, ready, items,
    pushed, trace, again, operands, code, s, result, last, u, call, test, h⟩
  exact ⟨origin, t, v, out, z, back, kept, via, ready, items, pushed, trace, again,
    operands, code, s, result, last, u, call, test, step _ _ _ _ _ call test h⟩

/-- The branch belongs to the invocation with these exact
selected bytes and commitment. -/
def EqualDecision (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  EqualThrough i count sig h signature key (EqualBranch h key)

/-- The selected payload and commitment determine whether the
dispatcher resumes with nil or concatenation begins. -/
theorem equalDecision (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    EqualDecision i count sig h signature key := by
  have ok := DigestLayout.ordered valid fit (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide))
  apply HashThrough.continueWith (equalTested valid fit unlock size)
  rintro _ _ _ _ ⟨origin, t, v, out, z, back, kept, via, ready, items,
    pushed, trace, again, operands, code, s, result, last, u, call, test⟩
  exact ⟨origin, t, v, out, z, back, kept, via, ready, items, pushed, trace, again,
    operands, code, s, result, last, u, call, test, test.branch (equalCode ok) (verifyFields ok)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
