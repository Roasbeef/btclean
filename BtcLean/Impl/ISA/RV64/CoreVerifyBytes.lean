import BtcLean.Impl.ISA.RV64.CoreCheckerShort

/-!
  # The operands of the ECDSA verification on RV64

  The checker keeps the key and the digest in its frame and the signature
  without its hash type in a copy.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The operands of the verification in the frame of the checker and in the
copy of the signature. -/
structure VerifyBytes (sp a : Word) (key digest body : List UInt8) (m : Memory) : Prop where
  /-- The key. -/
  key : ShaReply.argument m (sp + 64#64) (word key.length) = key
  /-- The digest. -/
  digest : ShaReply.argument m (sp + 32#64) 32 = digest
  /-- The vector with the signature. -/
  vec : Shortened sp a body m

end BtcLean.Impl.ISA.RV64.CoreSpend
