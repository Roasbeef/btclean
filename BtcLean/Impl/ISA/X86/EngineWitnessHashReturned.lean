import BtcLean.Impl.ISA.X86.EngineWitnessDigestReturn

/-!
  # The returned x86-64 HASH160 result on the selected caller

  Checked claims:
  * The constructed btcd execution returns through both linked
    wrappers to the instruction at opcodeHash160 +103.
  * HASH160 of the actual second unlocking push occupies the caller's
    result area. The SHA-256, Write and Sum primitives use explicit
    responses and independent private stack contents.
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

/-- All three modeled services operate at actual calls in the selected
run. Both linked wrappers then return with the key digest. -/
def HashResult (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
  ∃ u, ShaAt m i sig h signature key u ∧ ShaRequest u ∧
    ∀ first, ∃ back t w, shaReply first u = some back ∧
      WriteAt m sig signature key u back t w ∧
      ∀ second, ∃ v s, writeReply second w = some v ∧ AfterWrite m sig signature key u w v ∧
        SumAt m sig signature key u v s ∧
        ∀ third, ∃ out mid ret, sumReply third s = some out ∧
          AfterSum m sig signature key u s out ∧ AfterRipemd m sig signature key u out mid ∧
          AfterHash m sig signature key u mid ret

/-- After both checked wrapper returns, opcodeHash160 receives the
twenty-byte HASH160 digest of its own second unlocking push. -/
theorem hashReturned (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    HashResult i count sig h signature key := by
  have ok := DigestLayout.ordered valid fit (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide))
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses (unlock.pairLength.trans (by decide))
  obtain ⟨u, run, request, returns⟩ := ripemdSumReply valid fit unlock size
  refine ⟨u, run, request, ?_⟩
  intro first
  obtain ⟨back, t, w, reply, prev, next⟩ := returns first
  refine ⟨back, t, w, reply, prev, ?_⟩
  intro second
  obtain ⟨v, s, yes, after, enter, last⟩ := next second
  refine ⟨v, s, yes, after, enter, ?_⟩
  intro third
  obtain ⟨out, sum, done⟩ := last third
  obtain ⟨mid, resumed⟩ := done.leave enter.1 src
  obtain ⟨ret, returned⟩ := resumed.leave src
  exact ⟨out, mid, ret, sum, done, resumed, returned⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
