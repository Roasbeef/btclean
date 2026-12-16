import SailExecuteKeyRipemdClient
import BtcLean.Impl.ISA.ShaReply

/-!
  # A linked digest witness for every triple of scratch assignments

  Retain the reached states, the measured SHA-256 request and the
  register-based method requests in one path. Read the third slot
  from the actual returned engine stack.

  Checked claims:
  * Each triple of scratch memories realizes the continuation.
  * The third slot is the 20-byte key digest. The original signature,
    key, transaction and stack depth are live on return.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness.KeyHash (verifierMemory shaReply sumReply)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {coins : List Coin} {coin : Coin} {c q z : State} {first second third : Memory}
  {P : State → State → Prop}

/-- One connected invocation through all three measured service
responses reaches the specified publication and Step states. -/
def DigestRun (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token)
    (first second third : Memory) (c z : State) : Prop :=
  let sig := input.scriptSig.code.val
  let m := verifierMemory tx.body i input sig h
  ∃ u back t w v s out, shaReply first u = some back ∧
    WriteSelected tx coins i input coin h signature key u back t w ∧
    SumReached m sig signature key second u w v s ∧ sumReply third s = some out ∧
    DigestResult tx coins i input coin h signature key u s out c z

/-- Any three chosen scratch memories admit a complete paired
invocation with its continuation on the same final states. -/
theorem ThroughDigest.witness (run : ThroughDigest tx coins i input coin h signature key P)
    (first second third : Memory) :
    ∃ c z, DigestRun tx coins i input coin h signature key first second third c z ∧ P c z := by
  obtain ⟨u, _, possible, through⟩ := run
  obtain ⟨back, yes, reply⟩ := possible first
  obtain ⟨t, w, write, submits⟩ := through back reply
  obtain ⟨v, s, ready, sums⟩ := submits second
  obtain ⟨out, c, z, answer, result, next⟩ := sums third
  exact ⟨c, z, ⟨u, back, t, w, v, s, out, yes, write, ready, answer, result⟩, next⟩

/-- The resumed PC, ABI result, depth, third slice and transaction
come from the same engine state. -/
def DigestView (z : State) (body : TxBody) (i : Nat) (digest : List UInt8) : Prop :=
  let base := readLE z.mem (EngineWitness.window 0 + 288) 8
  let top := StackPush.slot base 2
  z.pc = btcdRV64EngineStepBase + 214 ∧ z.regs 10 = 0 ∧ z.regs 11 = 0 ∧
  readLE z.mem (EngineWitness.window 0 + 296) 8 = 3 ∧
  readLE z.mem (top + 8) 8 = 20 ∧ readLE z.mem (top + 16) 8 = 20 ∧
  ShaReply.argument z.mem (readLE z.mem top 8) (readLE z.mem (top + 8) 8) =
    digest ∧
  Spend.TxFixture.BodyAt z.mem (EngineWitness.window 0 + 8) i body

/-- The measured pointer and length in the top slice of the resumed
Step state yield HASH160 of the second unlocking push. -/
theorem Resumed.reads (endState : Resumed tx coins i input coin h signature key q c z) :
    DigestView z tx.body i (Hash160.hash160 key.data) := by
  obtain ⟨⟨_, pc, _, _, nil, noError, _⟩, stack, _⟩ := endState.client
  obtain ⟨array, count, _⟩ := stack.head
  obtain ⟨ptr, len, cap⟩ := stack.top
  change readLE z.mem (EngineWitness.window 0 + 288) 8 = EngineWitness.window 2 at array
  change readLE z.mem (StackPush.slot (EngineWitness.window 2) 2) 8 =
    EngineWitness.window 4 at ptr
  unfold DigestView
  intro base top
  dsimp only [top, base]
  rw [array]
  refine ⟨pc, nil, noError, count, len, cap, ?_, endState.body⟩
  rw [ptr]
  exact ShaReply.reads (by rw [len, Hash160.hash160_length]; rfl)
    (by rw [Hash160.hash160_length]; decide) stack.digest

/-- The witness for any supplied scratch triple has the measured
returned digest, caller registers and transaction view. -/
theorem DigestRun.reads (path : DigestRun tx coins i input coin h signature key
    first second third c z) : DigestView z tx.body i (Hash160.hash160 key.data) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, result⟩ := path
  obtain ⟨_, _, _, _, _, _, endState⟩ := result.caller
  exact endState.reads

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughDigest.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Resumed.reads
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.DigestRun.reads

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
