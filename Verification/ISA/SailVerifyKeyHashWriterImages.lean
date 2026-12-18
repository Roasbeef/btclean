import SailVerifyKeyHashParserFrame
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeHashReach

/-!
  # Image preservation under the signature writer services

  Checked claims:
  * The signing receiver, digest, zero fill and permitted private
    stack never change any installed code byte.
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

variable {bytes chunk hash signature : List UInt8} {s t u v w a b entry : State}
  {method : UInt8} {i j n : Nat} {ret : Word} {P Q : State → Prop}
  {body : TxBody} {tx : Tx} {input : TxIn} {coin : Coin} {token key : Script.Token}
  {size : hash.length = 20} {verdict : Bool}

/-- Every admitted writer reply preserves all client code outside
the writable 104-byte receiver and its private stack. -/
theorem writeImages (images : Loaded permissions Images s.mem)
    (request : Request bytes chunk ret s) (reply : Reply s t) :
    Loaded permissions Images t.mem := by
  apply codeKept images
  intro p text
  have frame := reply.2.2.2 p 1 (codeGap request.stack.2.2.2 text)
  rw [request.ctx] at frame
  exact frame.trans (Core.Sha.extendFramed _ _ _ _ p 1 (codeGap request.access.2.1 text))

/-- Finalizing either hash preserves code because the actual result,
receiver and private scratch are writable. -/
theorem finalImages (images : Loaded permissions Images s.mem)
    (request : FinalRequest bytes ret s) (reply : FinalReply s t) :
    Loaded permissions Images t.mem := by
  apply codeKept images
  intro p text
  have frame := reply.2.2
  rw [request.args.1, request.args.2, request.stack.1] at frame
  exact (frame p 1 (codeGap request.stack.2.2.2.2 text)).trans
    (Core.Sha.finalizeRead (codeGap request.area.2.1 text) (codeGap request.result.1 text))

/-- The existing memset response clears the actual writable
32-byte span without disturbing any executable byte. -/
theorem clearImages (images : Loaded permissions Images s.mem)
    (request : ClearRequest s) (reply : respond s = some t) :
    Loaded permissions Images t.mem := by
  have dst := request.2.2.2.2.2.1
  rw [request.2.2.1] at dst
  rw [Option.some.inj (reply.symm.trans request.cleared)]
  exact codeKept images fun p text => (codeGap dst text).read_store s.mem 0

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.writeImages
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.finalImages
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.clearImages

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
