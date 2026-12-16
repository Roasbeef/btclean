import BtcLean.Impl.ISA.Core.LegacyLocal
import BtcLean.Impl.ISA.RV64.VerifyKeyHashSelectedEntry

/-!
  # Reading the RV64 signature check from its local operands

  This compares the expected result of the signature check to Script
  at the hash call. The state supplies the actual key copy, shortened
  vector and method. It does not assert that the callee has returned.

  Checked claims:
  * For a matching key of supported shape the copied local objects give
    exactly the same signature test as the two original input vectors.
  * The expected test on the locals is the selected Script verdict.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open Core.Legacy (caller)
open Core.Legacy.Readback (checkLocal checkSignature)

variable {r q : Nat → Word} {ptr address array : Word} {hash : List UInt8}
  {method : UInt8} {s t : State} {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn}
  {signature key : Script.Token} {coins : List Coin} {b : BtcLean.Block}

set_option maxRecDepth 32768

/-- Evaluate the local signature test from the checker, script, local key,
shortened signature and hash type held in the reached registers. -/
def localTest (t : State) : Bool :=
  checkLocal t.mem (t.regs 8) (t.regs 11) (t.regs 22) (t.regs 9)
    (UInt32.ofNat (t.regs 14).toNat)

/-- The local key and shortened signature give the same expected result
as the original two interpreter vectors, with the original trailing mode. -/
theorem AtSignatureHash.local_eq [supplied : Core.CallerMemory (BitVec 64)]
    (h : AtSignatureHash hash signature.data key.data ptr address array r q method s t)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some method)
    (bound : signature.data.length ≤ 520) :
    localTest t = checkSignature t.mem (t.regs 8) (t.regs 11) array := by
  obtain ⟨_, _, _, _, _, _, mode, _⟩ := h.args
  rw [localTest, mode, method_of_word, h.liveAt.2.2.2.2.2]
  exact Core.Legacy.Readback.checkLocal_eq shape last bound h.memory.inputs.store.contents.1
    h.shortened h.memory.bytes.contents

/-- For the selected two-push P2PKH spend the expected check from the
RV64 local objects equals the independent verdict with flags clear. -/
theorem AtSignatureHash.local_of_weight
    (h : AtSignatureHash (supplied := caller tx i coin) hash signature.data key.data ptr
      address array r q method s t)
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some method) :
    localTest t = Script.scriptCheck .none coins i tx := by
  let supplied := caller tx i coin
  rw [h.local_eq shape last (seq.bounds signature (by simp)).2, h.liveAt.2.1]
  exact Core.Legacy.Readback.agrees_of_weight weight member ordered selected spent seq pk size
    same (h.memory.inputs.image.keepsCaller size) h.memory.inputs.store.contents.1
    (h.scriptStorage size) h.memory.inputs.code

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
