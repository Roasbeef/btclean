import BtcLean.Impl.ISA.RV64.ParserPassed

/-!
  # The limits of the RV64 signature parser

  The signature and the key are script elements, so their lengths have a
  limit. The signature is not empty, because btcd answers an empty one before
  it gets here.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (DerFailure keyParses signatureParses)

set_option maxRecDepth 32768

/-- The facts about the signature and the key that do not depend on the
memory. -/
structure Sizes (q : Args) (sig key : List UInt8) (method : UInt8) : Prop where
  /-- The last byte is the hash type. -/
  last : sig.getLast? = some method
  /-- Both come from the script stack. -/
  limit : sig.length ≤ 520 ∧ key.length ≤ 520
  /-- The slices fit their capacities, which are valid Go slice capacities. -/
  caps : (sig.length ≤ q.sigCap ∧ q.sigCap < 2 ^ 63) ∧ key.length ≤ q.keyCap ∧ q.keyCap < 2 ^ 63

end BtcLean.Impl.ISA.RV64.SigParse
