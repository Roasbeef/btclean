import SailVerifyKeyHashWriterImages

/-!
  # The three admitted calls in the regular signing path

  Checked claims:
  * Each external edge uses a checked writer, finalizer or clear
    request and its existing response at an aligned target.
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

/-- A signed-message service edge retains its measured data, link
and scratch contract, or uses the existing concrete zero fill. -/
def Service (s t : State) : Prop :=
  (∃ bytes chunk ret, Request bytes chunk ret s ∧ Reply s t) ∨
    (∃ bytes ret, FinalRequest bytes ret s ∧ FinalReply s t) ∨
    ClearRequest s ∧ respond s = some t

/-- The three original service entry points are aligned. -/
theorem Service.even (edge : Service s t) : s.pc.toNat % 2 = 0 := by
  rcases edge with ⟨_, _, _, request, _⟩ | ⟨_, _, request, _⟩ | ⟨request, _⟩
  · rw [request.target]; decide
  · rw [request.pc]; decide
  rw [request.1]; decide

/-- All original signing-service effects preserve the installed images. -/
theorem Service.images (images : Loaded permissions Images s.mem) (edge : Service s t) :
    Loaded permissions Images t.mem := by
  rcases edge with ⟨_, _, _, request, reply⟩ | ⟨_, _, request, reply⟩ | ⟨request, reply⟩
  · exact writeImages images request reply
  · exact finalImages images request reply
  exact clearImages images request reply

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.Service.even
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.Service.images

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
