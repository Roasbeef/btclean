import BtcLean.Impl.ISA.Core.LegacyLocal
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyHash

/-!
  # Reading the x86-64 SignatureHash arguments as a Script check

  The two local operands, method and active script come from the
  reached registers. Reading those operands at entry gives the same
  expected test as the two original stack items. The result concerns
  the arguments to the remaining work. It does not establish that the
  linked hash and ECDSA bodies return that result.

  Checked claims:
  * The hash type is the original unsigned byte in its entirety.
  * The expected local check equals the test on both stack vectors.
  * That check equals the selected input's clear-flags Script verdict.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

open Core.Legacy (checker)
open Core.Legacy.Readback (checkLocal checkSignature)

variable {tx : Tx} {i : Nat} {coin : Coin} {method : UInt8}

/-- Read the checker, active script, local SEC1 key, shortened signature
and 32-bit hash type from the callee's actual registers. -/
def signatureTest (t : State) : Bool :=
  checkLocal t.mem (t.regs 3) (t.regs 6) (t.regs 15) (t.regs 13)
    (UInt32.ofBitVec ((t.regs 8).truncate 32))

/-- Truncating the zero-extended method register to the ABI argument
width preserves every bit of the original unsigned byte. -/
theorem methodRegister (method : UInt8) :
    UInt32.ofBitVec ((method.toBitVec.zeroExtend 64).truncate 32) = method.toUInt32 := by
  simp [BitVec.zeroExtend, BitVec.truncate]

/-- The actual registers and local buffers at hash entry give exactly
the same signature test as the two original stack vectors. -/
theorem LegacyHashEntry.sameTest
    (h : LegacyHashEntry tx i coin hash signature key ptr address array method v u t)
    (good : Spend.HasKeyShape key) (bound : signature.length ≤ 520) :
    signatureTest t = checkSignature t.mem checker (t.regs 6) array := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call⟩ := h.reached.path
  rw [signatureTest, call.call.saved.2.2.1, call.call.saved.2.2.2.2.1,
    h.args.2, methodRegister]
  exact Core.Legacy.Readback.checkLocal_eq good h.reached.last bound
    call.memory.stack.storage.1 call.shorter h.reached.localKey

/-- For a selected matching P2PKH input the check read from the reached
local copies is the clear-flags Script verdict on the original input. -/
theorem LegacyHashEntry.agrees {b : BtcLean.Block} {coins : List Coin} {input : TxIn}
    {signature key : Script.Token}
    (h : LegacyHashEntry tx i coin hash signature.data key.data ptr address array method v u t)
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (orderedCoins : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (good : Spend.HasKeyShape key.data) :
    signatureTest t = Script.scriptCheck .none coins i tx := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call⟩ := h.reached.path
  obtain ⟨storage, script⟩ := call.memory.legacyScript size
  rw [h.sameTest good (seq.bounds signature (by simp)).2, h.args.1]
  exact Core.Legacy.Readback.agrees_of_weight weight member orderedCoins selected spent seq pk
    size same (call.memory.source.keepsLegacy size) call.memory.stack.storage.1 storage script

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
