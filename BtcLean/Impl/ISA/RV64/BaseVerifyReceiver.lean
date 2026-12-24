import BtcLean.Impl.ISA.RV64.BaseVerifyFrame

/-!
  # The fields of the RV64 base verifier

  The parser of the signature leaves a base verifier in memory. The Verify
  method finds the script code, the signature, the key and the engine in it.
-/

namespace BtcLean.Impl.ISA.RV64.BaseVerify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned)

/-- The fields of the base verifier. -/
structure Receiver (c : Call) (code sig key : List UInt8) (method : UInt8) (m : Memory) :
    Prop where
  /-- The engine. -/
  engine : readLE m c.ptr 8 = c.vm
  /-- The whole signature. -/
  sigAt : readLE m (c.ptr + 8) 8 = c.sig ∧ readLE m (c.ptr + 16) 8 = word sig.length
  /-- The signature without its hash type. -/
  derAt : readLE m (c.ptr + 32) 8 = c.der ∧ readLE m (c.ptr + 40) 8 = word sig.dropLast.length ∧
    readLE m (c.ptr + 48) 8 = word c.derCap
  /-- The public key. -/
  keyAt : readLE m (c.ptr + 56) 8 = c.key ∧ readLE m (c.ptr + 64) 8 = word key.length ∧
    readLE m (c.ptr + 72) 8 = word c.keyCap
  /-- The script code. -/
  scriptAt : readLE m (c.ptr + 80) 8 = c.src ∧ readLE m (c.ptr + 88) 8 = word code.length ∧
    readLE m (c.ptr + 96) 8 = word c.cap
  /-- The hash type. -/
  method : readLE m (c.ptr + 104) 4 = method.toBitVec.zeroExtend 64

end BtcLean.Impl.ISA.RV64.BaseVerify
