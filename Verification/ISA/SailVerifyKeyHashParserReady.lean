import SailVerifyKeyHashParserVerified

/-!
  # Resuming either signing method in one checker

  Checked claims:
  * Both paths retain the original caller and result
    bytes. A verified or failed parser return can use
    the measured checker and public exits.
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

/-- The interpreter consumes the result reached through the
checker and helper and returns to this public caller. -/
def Exit [supplied : Core.CallerMemory (BitVec 64)]
    (hash signature bytes : List UInt8) (ok : Bool) (ptr address array : Word)
    (t w o final : State) : Prop :=
  ∃ u z, Published hash signature bytes ok ptr address array t w o u z ∧
    PublicExit hash signature bytes ptr address array ok z final

/-- Both signing arms supply the actual digest, matching input
and selected caller. Either verifier result must use the same
measured +342 resume site with the preserved caller frame. -/
def Ready (tx : Tx) (i : Nat) (coin : Coin) (hash signature bytes : List UInt8)
    (method : UInt8) (ok : Bool) (ptr address array : Word) (t w x : State) : Prop :=
  let supplied := caller tx i coin
  let digest := Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i method.toUInt32
  @CheckerResumed supplied hash signature bytes ptr address array t.regs w.regs digest x ∧
    Loaded permissions Images x.mem ∧
    ShaReply.argument x.mem (x.regs 10) 32 = digest.bytes ∧ returnedTest x = ok ∧
    ∀ {v p o}, AtPubParse bytes x v p → Loaded permissions Images o.mem →
      o.pc = coreRV64CheckECDSASignatureBase + 342 → GetOp.Restored v.regs o.regs →
      PubWrites x.mem o.mem → o.regs 10 = (if ok then 1 else 0) →
      ∃ final, @Exit supplied hash signature bytes ok ptr address array t w o final

/-- Each regular writer return carries the initial handler frame
and measured digest into the common verifier continuation. -/
theorem regularReady
    (origin : Writer.Origin tx i coin hash signature bytes method ok ptr address array s t w entry)
    (result : Writer.Result tx i hash signature method ok entry x)
    (size : hash.length = 20) (shape : Spend.HasKeyShape bytes)
    (pos : 0 < signature.length) (bound : signature.length ≤ 520) :
    Ready tx i coin hash signature bytes method ok ptr address array t w x := by
  let supplied := caller tx i coin
  obtain ⟨_, _, _, _, _, call⟩ := origin.2.1.path
  refine ⟨result.2.2.1.resume call size shape bound, result.2.1, result.2.2.2.1,
    result.2.2.2.2, ?_⟩
  intro v p o parsed images pc restored frame value
  obtain ⟨u, z, final, back, exit⟩ :=
    origin.finish result size shape pos bound parsed images pc restored frame value
  exact ⟨final, u, z, back, exit⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.regularReady

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser
