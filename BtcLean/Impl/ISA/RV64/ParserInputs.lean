import BtcLean.Impl.ISA.RV64.ParserSizes

/-!
  # The memory facts of the RV64 signature parser

  The parser and its callers read the signature, the key and the constants of
  the encoding checks.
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

/-- Everything that the parser and its callers read. -/
structure Inputs (p : Permissions) (H : GoHeap) (V : Service) (a : StackArea) (thread vm : Word)
    (flags : Script.Flags) (q : Args) (sig key : List UInt8) (m : Memory) : Prop
    extends World p H a thread vm flags m where
  /-- The code and the constants of the secp256k1 package. -/
  image : ∀ x, V.image x → a.Input p H m x ∧ m x = V.bytes x
  /-- The public key. -/
  keyAt : Bytes p H a m q.key key
  /-- The signature. -/
  sigAt : Bytes p H a m q.sig sig

end BtcLean.Impl.ISA.RV64.SigParse
