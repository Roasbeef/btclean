import BtcLean.Impl.ISA.Spend.KeyHashHandlers
import BtcLean.Impl.ISA.RV64.EngineWitnessSumResult
import BtcLean.Impl.ISA.X86.EngineWitnessSumResult
import BtcLean.Impl.ISA.RV64.VerifyKeyHashShaCall
import BtcLean.Impl.ISA.X86.VerifyUnlockShaConstructor

/-!
  # The selected key at the four linked hash callers

  The two Go callers resume at different wrapper offsets. Reading
  the returned pointer and length on each ABI gives the same bytes
  even if all six scratch regions differ. The Core paths reach
  their constructors with the key copies still live.

  Checked claims:
  * The modeled Sum return slices both contain the independent
    HASH160 of the selected public key.
  * Both Core callers enter SHA-256 with that same selected key.

  This covers the hash calls up to the stated points. Neither
  interpreter has yet compared the digest or checked a signature.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory)

variable {i count : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash sig : List UInt8}

open RV64.EngineWitness.KeyHash in
/-- The RV64 caller resumes through all three primitive
responses and reaches the given Sum return state. -/
def RV64Return (i count : Nat) (sig h : List UInt8) (signature key : Token)
    (first second third : Memory) (out : BtcLean.Impl.Btcd.RiscV.State) : Prop :=
  let m := RV64.EngineWitness.DigestLayout.memory i count sig (payToPubKeyHashScript h)
  ∃ u back t w v s, ShaAt m i sig h signature key u ∧ ShaRequest u ∧
    shaReply first u = some back ∧ WriteAt m sig signature key u back t w ∧
    writeReply second w = some v ∧ AfterWrite m sig signature key u w v ∧
    SumAt m sig signature key u v s ∧ sumReply third s = some out ∧
    AfterSum m sig signature key u s out

open X86.EngineWitness.KeyHash in
/-- The x86-64 caller resumes through all three primitive
responses and reaches the given Sum return state. -/
def X86Return (i count : Nat) (sig h : List UInt8) (signature key : Token)
    (first second third : Memory) (out : X86.State) : Prop :=
  let m := X86.EngineWitness.DigestLayout.memory i count sig (payToPubKeyHashScript h)
  ∃ u back t w v s, ShaAt m i sig h signature key u ∧ ShaRequest u ∧
    shaReply first u = some back ∧ WriteAt m sig signature key u back t w ∧
    writeReply second w = some v ∧ AfterWrite m sig signature key u w v ∧
    SumAt m sig signature key u v s ∧ sumReply third s = some out ∧
    AfterSum m sig signature key u s out

/-- The returned slices identify the same 20 bytes through the
two distinct ABI register pairs, regardless of primitive scratch. -/
def GoDigests (i count : Nat) (sig hash : List UInt8) (signature key : Token) : Prop :=
  ∀ (r₁ r₂ r₃ x₁ x₂ x₃ : Memory),
    ∃ (r : BtcLean.Impl.Btcd.RiscV.State) (x : X86.State),
      RV64Return i count sig hash signature key r₁ r₂ r₃ r ∧
      X86Return i count sig hash signature key x₁ x₂ x₃ x ∧
      let rv := ShaReply.argument r.mem (r.regs 10) (r.regs 11)
      let amd := ShaReply.argument x.mem (x.regs 0) (x.regs 3)
      rv = Hash160.hash160 key.data ∧ amd = rv ∧ (amd = hash ↔ Hash160.hash160 key.data = hash)

/-- With independent scratch choices the two Go callers return
the exact digest of the same key from the same unlocking script. -/
theorem goDigests (rv : RV64.EngineWitness.KeyHash.SumResult i count sig hash signature key)
    (amd : X86.EngineWitness.KeyHash.SumResult i count sig hash signature key) :
    GoDigests i count sig hash signature key := by
  intro r₁ r₂ r₃ x₁ x₂ x₃
  obtain ⟨a, ra, qa, rs⟩ := rv
  obtain ⟨b, c, d, rb, rc, rw⟩ := rs r₁
  obtain ⟨e, f, re, rf, rg, rr⟩ := rw r₂
  obtain ⟨r, rh, ri⟩ := rr r₃
  obtain ⟨u, xu, qu, xs⟩ := amd
  obtain ⟨v, w, y, xv, xw, xz⟩ := xs x₁
  obtain ⟨z, s, xe, xf, xg, xr⟩ := xz x₂
  obtain ⟨x, xh, xi⟩ := xr x₃
  refine ⟨r, x, ⟨a, b, c, d, e, f, ra, qa, rb, rc, re, rf, rg, rh, ri⟩,
    ⟨u, v, w, y, z, s, xu, qu, xv, xw, xe, xf, xg, xh, xi⟩, ?_⟩
  have length := Hash160.hash160_length key.data
  have riscvBytes : ShaReply.argument r.mem (r.regs 10) (r.regs 11) = Hash160.hash160 key.data := by
    rw [ri.result.1, ri.result.2.1]
    exact ShaReply.reads (by rw [length]; rfl) (by rw [length]; decide) ri.digest
  have amdBytes : ShaReply.argument x.mem (x.regs 0) (x.regs 3) = Hash160.hash160 key.data := by
    rw [xi.result.1, xi.result.2.1]
    exact ShaReply.reads (by rw [length]; rfl) (by rw [length]; decide) xi.digest
  exact ⟨riscvBytes, amdBytes.trans riscvBytes.symm, by rw [amdBytes]⟩

/-- Both btcd callers have the selected key digest at their Sum
returns, and both Core callers have selected this key at the
linked SHA-256 constructor calls. -/
def HashCalls (i count : Nat) (sig hash : List UInt8) (signature key : Token) : Prop :=
  GoDigests i count sig hash signature key ∧
    RV64.VerifySplitFixture.KeyHash.Constructor sig hash signature.data key.data ∧
    ∃ array ptr address fresh last ctor,
      X86.Verify.SequencePool.KeyHash.ShaCall sig hash signature.data key.data
        array ptr address fresh last ctor

/-- On the same ordered spent coins and selected input, both
btcd Sum return slices agree with the specified HASH160. Both
Core constructors are reached with the same public key. -/
theorem hashCalls_four (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashCalls i tx.body.inputs.val.length input.scriptSig.code.val hash signature key := by
  have valid : i < tx.body.inputs.val.length := by
    rw [← ordered]
    exact (List.getElem?_eq_some_iff.mp spent).choose
  exact ⟨goDigests (RV64.EngineWitness.KeyHash.ripemdSumReply valid fit seq size)
    (X86.EngineWitness.KeyHash.ripemdSumReply (List.getElem?_eq_some_iff.mp selected).choose
      fit seq size), RV64.VerifySplitFixture.KeyHash.callSha seq pk size,
    X86.Verify.SequencePool.KeyHash.callSha seq pk size⟩

/-- A transaction in a block within the weight limit fits the
constructor layout for the four linked hash calls. -/
theorem hashCalls_four_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashCalls i tx.body.inputs.val.length input.scriptSig.code.val hash signature key :=
  hashCalls_four (SequenceFixture.count_of_weight weight member) ordered selected spent seq pk size

end BtcLean.Impl.ISA.Spend.KeyHashFixture
