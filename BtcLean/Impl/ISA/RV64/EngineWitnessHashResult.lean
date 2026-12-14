import BtcLean.Impl.ISA.RV64.EngineWitnessHashReturn

/-!
  # RV64 btcd returns the selected public-key hash to opcodeHash160

  SHA-256, Write and Sum remain explicit primitive responses.
  The linked caller code between and after these responses is
  checked against the pinned images, including both final returns.

  Checked claims:
  * The same caller reaches opcodeHash160 +94 for every choice
    of scratch contents at the three modeled primitive calls.
  * The twenty stack result bytes equal Lean HASH160 of the key.
    The handler has not yet copied them into the allocated object.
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

/-- The same selected caller reaches each service and subsequently both
checked returns, retaining the intermediate states and the digest. -/
def HashResultIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) : Prop :=
  ∃ u, ShaAt m i sig h signature key u ∧ ShaRequest u ∧
    ∀ first, ∃ back t w, shaReply first u = some back ∧
      WriteAt m sig signature key u back t w ∧
      ∀ second, ∃ v s, writeReply second w = some v ∧ AfterWrite m sig signature key u w v ∧
        SumAt m sig signature key u v s ∧
        ∀ third, ∃ out a b, sumReply third s = some out ∧ AfterSum m sig signature key u s out ∧
          AfterRipemd m sig signature key out a ∧ AfterHash m sig signature key a b

/-- The same checkpoint in the original zero-filled caller. -/
def HashResult (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  HashResultIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key

/-- The selected two-push caller returns from Ripemd160 and Hash160 with
the exact twenty bytes of Lean HASH160 on the second payload. -/
theorem hashReturnedIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    HashResultIn initial i sig h signature key := by
  obtain ⟨u, run, request, returns⟩ := ripemdSumReplyIn valid fit unlock size ok
  refine ⟨u, run, request, ?_⟩
  intro first
  obtain ⟨back, t, w, reply, prev, next⟩ := returns first
  refine ⟨back, t, w, reply, prev, ?_⟩
  intro second
  obtain ⟨v, s, yes, after, enter, again⟩ := next second
  refine ⟨v, s, yes, after, enter, ?_⟩
  intro third
  obtain ⟨out, answer, sum⟩ := again third
  obtain ⟨a, step⟩ := sum.leave enter (sum.links run prev after enter)
  obtain ⟨b, done⟩ := step.leave (DigestLayout.codeIn ok 35 rfl (by decide +kernel))
  exact ⟨out, a, b, answer, sum, step, done⟩

/-- The original caller specializes this path to its initial memory. -/
theorem hashReturned (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    HashResult i count sig h signature key :=
  hashReturnedIn valid fit unlock size (stock valid fit unlock size)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
