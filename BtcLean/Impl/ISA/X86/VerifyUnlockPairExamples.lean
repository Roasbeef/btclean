import BtcLean.Impl.ISA.X86.VerifyUnlockPairWitness
import BtcLean.Impl.ISA.Spend.LegacyHashInvalidPair

/-!
  # The x86-64 P2PKH signed input and parsed failure

  The third input in each fixture takes missing-output SINGLE.
  Both parse the original key and two full-width scalar fields.

  Checked claims:
  * The valid signature reaches the public RET with RAX one and status zero.
  * The parsed invalid signature reaches the same caller with RAX zero and status two.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload reader headers)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open Eval.Checker
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z back t d y q req w done alloc next : State} {ok : Bool}
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

variable {left right : List UInt8} {k out : State} {copy : CheckerCopy}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {method : UInt8} {block : BtcLean.Block} {sign pub : Script.Token}

open Spend.LegacyHashExample
open private sampleBlock from BtcLean.Impl.ISA.Spend.LegacyHashParsedSignature

/-- The signed third input reaches the checked public return and
agrees with the true result of the selected Script check. -/
theorem signedAccepted (rep : Faithful encode sig) :
    let f := signedSingle
    ∃ left right out, Pair32 f.signature.data.dropLast left right ∧
      PublicSingle encode sig f.tx 2 f.input f.coin f.hash f.signature f.key 0x83 left right true ∧
      SinglePairResult encode sig f.tx 2 f.coin f.hash f.signature.data f.key.data 0x83
        left right true out ∧
      out.pc = 0x5000 ∧ out.regs 0 = 1 ∧ (readLE out.mem (registers 9) 4).truncate 32 = 0 ∧
      Script.scriptCheck .none signedCoins 2 f.tx = true := by
  intro f
  obtain ⟨passed, last, single, missing⟩ := signedSingle_fields
  obtain ⟨left, right, pair, first, second, lo, hi⟩ := signedSingle_fields32
  have weight : sampleBlock.WeightWithinLimit := by decide +kernel
  have member : f.tx ∈ sampleBlock.txs.val := .head _
  have spent : signedCoins[2]? = some f.coin := rfl
  have run := reachPublicPair_of_weight rep weight member rfl f.selected spent f.seq f.pk
    f.size f.same f.good passed.1 last single missing pair first second lo hi
  rw [signedSingle_accepts] at run
  obtain ⟨out, result, pc, one, zero⟩ := run.witness
  exact ⟨left, right, out, pair, run, result, pc, one, zero, signedSingle_accepts⟩

/-- The invalid signature passes both parsers but fails ECDSA. The
public RET reports false with error 2, as the independent rule requires. -/
theorem invalidRejected (rep : Faithful encode sig) :
    let f := invalidSingle
    ∃ left right out, Pair32 f.signature.data.dropLast left right ∧
      Spend.keyParses f.key.data = true ∧ Spend.signatureParses f.signature.data.dropLast = true ∧
      PublicSingle encode sig f.tx 2 f.input f.coin f.hash f.signature f.key 0x83 left right false ∧
      SinglePairResult encode sig f.tx 2 f.coin f.hash f.signature.data f.key.data 0x83
        left right false out ∧
      out.pc = 0x5000 ∧ out.regs 0 = 0 ∧ (readLE out.mem (registers 9) 4).truncate 32 = 2 ∧
      Script.scriptCheck .none invalidCoins 2 f.tx = false := by
  intro f
  obtain ⟨passed, last, single, missing, _, _⟩ := invalidSingle_fields
  obtain ⟨left, right, pair, first, second, lo, hi⟩ := invalidSingle_fields32
  obtain ⟨_, weight, member⟩ := invalidSingle_member
  have spent : invalidCoins[2]? = some f.coin := rfl
  have run := reachPublicPair_of_weight rep weight member rfl f.selected spent f.seq f.pk
    f.size f.same f.good passed.1 last single missing pair first second lo hi
  rw [invalidSingle_rejects] at run
  obtain ⟨out, result, pc, zero, two⟩ := run.witness
  exact ⟨left, right, out, pair, passed.1, passed.2, run, result, pc, zero, two,
    invalidSingle_rejects⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
