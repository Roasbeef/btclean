import SailVerifyKeyHashParserPublic

/-!
  # Witnessing one paired parsed execution

  Checked claims:
  * The true and false status words at the actual public
    return are reached by the same execution that supplied
    the measured x10 digest and verified fields.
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

/-- One concrete response sequence connects the selected signing
route, verifier invocation and original public return. -/
def PublicRun (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn) (hash : List UInt8)
    (token key : Script.Token) (method : UInt8) (ok : Bool) (x final : State) : Prop :=
  ∃ left right pad skip ptr address array t w v p n o,
    LaxFields token.data.dropLast left right pad skip ∧
    Arrival tx i coin input hash token key method ok ptr address array t w x ∧
    Verified encode sig token.data key.data left right pad skip x v p n o ok ∧
    @Exit (caller tx i coin) hash token.data key.data ok ptr address array t w o final

/-- A paired public execution uses the actual parser result
and verifier return and exposes the selected 32-byte digest,
restored caller, public bit and measured status word. -/
theorem Public.witness
    (path : Public encode sig tx i coin input hash token key method ok) :
    ∃ x final,
      PublicRun encode sig tx i coin input hash token key method ok x final ∧
      ShaReply.argument x.mem (x.regs 10) 32 =
        (Script.Sighash.legacy (Spend.keyHashCode hash token.data) tx i method.toUInt32).bytes ∧
      final.pc = 0x6200 ∧ GetOp.Restored regs final.regs ∧
      final.regs 10 = (if ok then 1 else 0) ∧
      (readLE final.mem 0x4000 4).truncate 32 = (if ok then 0 else 2) := by
  let supplied := caller tx i coin
  obtain ⟨left, right, pad, skip, pair, hashRun⟩ := path
  obtain ⟨ptr, address, array, t, w, x, before, v, p, given, finish⟩ := hashRun.witness
  obtain ⟨n, o, actual⟩ := given.witness
  obtain ⟨checkedRun, final, exit⟩ := finish n o actual
  refine ⟨x, final, ⟨left, right, pad, skip, ptr, address, array, t, w, v, p, n, o, pair,
    before, checkedRun, exit⟩, before.read.1, ?_⟩
  obtain ⟨_, _, _, done⟩ := exit
  exact done.2

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.Public.witness

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser
