import BtcLean.Impl.ISA.Spend.KeyHashFour
import BtcLean.Impl.ISA.RV64.EngineWitnessHashMapped
import BtcLean.Impl.ISA.RV64.VerifyKeyHashEnter
import BtcLean.Impl.ISA.X86.EngineWitnessHashMapped
import BtcLean.Impl.ISA.X86.VerifyUnlockPoolHash

/-!
  # The same stack at all four OP_HASH160 handlers

  The two btcd slots for the key refer to the same byte slice.
  Each Core interpreter owns two disjoint key buffers. Both layouts
  represent the same logical stack before the hash operation.

  Checked claims:
  * The four linked paths reach their respective OP_HASH160 entries.
  * The independent interpreter hashes the top key, leaves the
    original pair in place and charges operation two.

  The hash step below describes the specification. The machine
  traces stop at handler entry, before computation of the digest.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

/-- Independent execution reads OP_HASH160 as a one-byte token
and replaces just the top key with its 20-byte hash. -/
theorem stack_after_hash (hash signature key : List UInt8) (checker : SignatureChecker) :
    Token.read 169 (20 :: (hash ++ [136, 172])) =
      some (⟨169, []⟩, 20 :: (hash ++ [136, 172])) ∧
    Interpreter.step ⟨.none, .base, checker, payToPubKeyHashScript hash⟩ ⟨169, []⟩ 2
      ⟨[key, key, signature], [], [], 1, 1, none, 0⟩ =
      .ok ⟨[Hash160.hash160 key, key, signature], [], [], 2, 2, none, 0⟩ ∧
    (Hash160.hash160 key).length = 20 :=
  ⟨rfl, rfl, Hash160.hash160_length key⟩

/-- All four callers reach the linked hash handler with a key
on top of the original pair. The independent interpreter reaches
the same three-item stack after the first locking opcode. -/
def Handlers (i count : Nat) (sig hash : List UInt8) (signature key : Token) : Prop :=
  RV64.EngineWitness.KeyHash.MappedRun i count sig hash signature key ∧
    X86.EngineWitness.KeyHash.MappedRun i count sig hash signature key ∧
    RV64.VerifySplitFixture.KeyHash.AtHash sig hash signature.data key.data ∧
    X86.Verify.SequencePool.KeyHash.AtHash sig hash signature.data key.data ∧
    ∀ checker,
      eval .none .base checker 0 sig [] = .ok [key.data, signature.data] ∧
      Interpreter.step ⟨.none, .base, checker, payToPubKeyHashScript hash⟩ ⟨118, []⟩ 1
        (ExecState.initial [key.data, signature.data] 0) =
        .ok ⟨[key.data, key.data, signature.data], [], [], 1, 1, none, 0⟩

/-- The four machine states at OP_HASH160 carry the same selected
input's signature and key, regardless of either payload's validity. -/
theorem handlers_four (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    Handlers i tx.body.inputs.val.length input.scriptSig.code.val hash signature key := by
  have valid : i < tx.body.inputs.val.length := by
    rw [← ordered]
    exact (List.getElem?_eq_some_iff.mp spent).choose
  exact ⟨RV64.EngineWitness.KeyHash.mapped valid fit seq size,
    X86.EngineWitness.KeyHash.mapped (List.getElem?_eq_some_iff.mp selected).choose fit seq size,
    RV64.VerifySplitFixture.KeyHash.enterHash seq pk size,
    X86.Verify.SequencePool.KeyHash.enterHash seq pk size,
    fun checker => (stack_after_dup seq size checker).2.2⟩

/-- Block weight supplies the constructor bound for the four
linked prefixes through OP_HASH160 dispatch. -/
theorem handlers_four_of_weight {b : Block} (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    Handlers i tx.body.inputs.val.length input.scriptSig.code.val hash signature key :=
  handlers_four (SequenceFixture.count_of_weight weight member) ordered selected spent seq pk size

end BtcLean.Impl.ISA.Spend.KeyHashFixture
