import BtcLean.Impl.ISA.RV64.ExecuteVerifierCall
import BtcLean.Impl.ISA.RV64.ExecuteVerifierExit
import BtcLean.Impl.ISA.RV64.ExecuteVerifierPublish
import BtcLean.Impl.ISA.RV64.ExecuteVerifierSpill
import BtcLean.Impl.ISA.RV64.ExecuteVerifierTest
import BtcLean.Impl.ISA.RV64.ExecuteVerifierTransfer
import BtcLean.Impl.ISA.RV64.ExecuteVerifierZero
import BtcLean.Impl.ISA.RV64.RecordRun

/-!
  # The base verifier that the RV64 constructor writes

  A Go interface value for a verifier is a tag byte and the fields. The tag
  says that the object is a base verifier.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute

set_option maxRecDepth 32768

/-- A tagged base verifier in memory. -/
structure Object (vm : Word) (q : Args) (cur : Cursor) (keyLen sigLen size : Nat)
    (method : UInt8) (at_ : Word) (m : Memory) : Prop where
  /-- The tag of a base verifier. -/
  tag : readLE m at_ 1 = 1
  /-- The fields. -/
  fields : ∃ r, Fields vm q cur keyLen sigLen size method r ∧ VerifierSlots m (at_ + 8) r

end BtcLean.Impl.ISA.RV64.SigParse
