import SailVerifyKeyHashWriterHashWitness
import SailVerifyKeyHashWitness

/-!
  # Resuming the regular signing caller

  Checked claims:
  * The measured checker return and two interpreter
    returns use the same selected input, paired release
    and published byte under either verdict.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open VerifySplitFixture.KeyHash.LegacyWriter
open VerifySplitFixture.KeyHash.LegacyWriter.Modes
open Tokenizer (word)

set_option maxRecDepth 65536

open Core.Legacy (caller)
open BtcLean.Secp256k1
open Core.SecpParse (Pair32 Faithful)

variable {hash signature bytes left right : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool}
  {ptr address array : Word} {s t u v w x p n o z entry : State}
  {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {token key : Script.Token}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8}
  {size : hash.length = 20} {after : Continuation}

/-- A response at +342 preserving the original verifier frame
and Boolean takes the actual checker and helper returns. The
published result then selects the matching public status. -/
theorem Origin.finish
    (origin : Origin tx i coin hash signature bytes method ok ptr address array s t w entry)
    (result : Result tx i hash signature method ok entry x)
    (size : hash.length = 20) (shape : Spend.HasKeyShape bytes)
    (pos : 0 < signature.length) (bound : signature.length ≤ 520)
    (parse : AtPubParse bytes x v p) (images : Loaded permissions Images o.mem)
    (pc : o.pc = coreRV64CheckECDSASignatureBase + 342)
    (restored : GetOp.Restored v.regs o.regs) (frame : PubWrites x.mem o.mem)
    (value : o.regs 10 = if ok then 1 else 0) :
    let supplied := caller tx i coin
    ∃ u z final, @Published supplied hash signature bytes ok ptr address array t w o u z ∧
      @PublicExit supplied hash signature bytes ptr address array ok z final := by
  let supplied := caller tx i coin
  have history := origin.2.1
  obtain ⟨a, b, checker, grant, copy, call⟩ := history.path
  have post := result.2.2.1
  have start := post.resume call size shape bound
  obtain ⟨u, z, release, ret, stored⟩ := finishChecker parse checker grant copy call
    post start size pos bound pc restored frame ok value
  obtain ⟨final, exit⟩ := stored.publicExit size history.headersAt history.space
  have path := publish images release ret
  exact ⟨u, z, final, ⟨release, ret, stored, path⟩, pairedExit path.2.2 exit⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.Origin.finish

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
