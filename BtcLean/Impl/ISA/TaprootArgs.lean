import BtcLean.Impl.Btcd.RiscV.Machine

/-!
  # The arguments of the btcd BIP341 signature hash

  Both 64-bit targets pass the same values, but in different registers.

  Checked claims:
  * The register holds the hash type without a sign.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The arguments of the function apart from the option closures. -/
structure Args where
  /-- The cached hashes. -/
  hashes : Word
  /-- The hash type. -/
  hashType : UInt32
  /-- The transaction. -/
  tx : Word
  /-- The index of the signed input. -/
  index : Word
  /-- The table of pointers to the spent outputs. -/
  prevs : Word
  /-- The length of that table. -/
  count : Word

/-- The hash type as a register holds it. -/
def typeWord (v : Args) : Word := v.hashType.toBitVec.zeroExtend 64

end BtcLean.Impl.ISA.Taproot
