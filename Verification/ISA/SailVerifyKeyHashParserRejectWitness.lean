import SailVerifyKeyHashParserRejected

/-!
  # A concrete response path on parser failure

  Checked claims:
  * One failed response sequence retains the exact digest,
    returns zero and stores status two through the original
    handler and same restored public caller.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open BtcLean.Secp256k1
open Tokenizer (word)

set_option maxRecDepth 65536

open Core.Legacy (caller)
open Core.SequencePool (headers payload)
open BtcLean.Secp256k1
open Core.SecpParse (LaxFields Faithful)
open VerifySplitFixture.KeyHash.LegacyWriter
open Script.Sighash (isSingle)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8} {token key : Script.Token}
  {hash signature bytes left right : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool} {pad skip : Nat}
  {ptr address array : Word} {s t w x a v p n o z final entry : State}
  {size : hash.length = 20}

/-- This measured hash return and failed parser lead to the same
public result for the chosen key and signature. -/
def RejectedRun (encode : Point → Vector UInt8 64)
    (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn) (hash : List UInt8)
    (token key : Script.Token) (method : UInt8) (x final : State) : Prop :=
  ∃ ptr address array t w v p o,
    Arrival tx i coin input hash token key method false ptr address array t w x ∧
    Failed encode token.data key.data x v p o ∧
    @Exit (caller tx i coin) hash token.data key.data false ptr address array t w o final

/-- The original parser replies witness a single paired
execution through the false return and status two. -/
theorem Rejected.witness
    (run : Rejected encode tx i coin input hash token key method) :
    ∃ x final,
      RejectedRun encode tx i coin input hash token key method x final ∧
      ShaReply.argument x.mem (x.regs 10) 32 =
        (Script.Sighash.legacy (Spend.keyHashCode hash token.data) tx i method.toUInt32).bytes ∧
      final.pc = 0x6200 ∧ GetOp.Restored regs final.regs ∧ final.regs 10 = 0 ∧
      (readLE final.mem 0x4000 4).truncate 32 = 2 := by
  let supplied := caller tx i coin
  obtain ⟨limit, hashRun⟩ := run
  obtain ⟨ptr, address, array, t, w, x, before, parse, finish⟩ := hashRun.witness
  obtain ⟨v, p, o, actual⟩ := parse.witness limit
  obtain ⟨both, final, exit⟩ := finish v p o actual
  refine ⟨x, final, ⟨ptr, address, array, t, w, v, p, o, before, both, exit⟩, before.read.1, ?_⟩
  obtain ⟨_, _, _, done⟩ := exit
  exact done.2

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.Rejected.witness

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser
