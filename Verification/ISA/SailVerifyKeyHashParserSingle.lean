import SailVerifyKeyHashParserReady
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxSingle

/-!
  # The common checker on missing-output SINGLE

  Checked claims:
  * The actual exceptional digest and matched key are
    retained through the parser return, checker, helper
    and public exit.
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

/-- The missing-output path keeps the earlier grant and result
space through the verified return and public cleanup. -/
theorem singleReady
    (path : SingleCall tx i coin hash signature bytes method ok ptr address array s t w x)
    (size : hash.length = 20) (pos : 0 < signature.length) (bound : signature.length ≤ 520)
    (arr : array = headers 4)
    (space : Core.Heap.Fresh (retained ptr address array signature bytes)
      permissions.readable permissions.writable 0 0 (Core.SequencePool.payload 2) 1) :
    Ready tx i coin hash signature bytes method ok ptr address array t w x := by
  let supplied := caller tx i coin
  obtain ⟨a, b, entry, _, site, _, post, _, loaded, start, data, agrees⟩ := path
  obtain ⟨checker, grant, copy, call, _, _⟩ := site
  refine ⟨start, loaded, data, agrees, ?_⟩
  intro v p o parsed images pc restored frame value
  obtain ⟨u, z, release, ret, result⟩ := parsed.result checker.2.1 grant copy call post start
    size pos bound pc restored frame ok value
  obtain ⟨final, exit⟩ := result.publicExit size arr space
  have pair := publish images release ret
  exact ⟨final, u, z, ⟨release, ret, result, pair⟩, pairedExit pair.2.2 exit⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.singleReady

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser
