import BtcLean.Impl.ISA.RV64.DigestBlocks

/-!
  # The code of btcd's OP_RIPEMD160 and OP_HASH160 on RV64

  Both functions copy the digest from the stack straight to the array. They
  have the same offsets.

  Checked claims:
  * Both functions have the shape of a hash opcode.
-/

namespace BtcLean.Impl.ISA.RV64.Digest

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions}

/-- The numbers of both functions. -/
def ripemdLayout : DigestLayout := ⟨112, 20, 60, 82, 94, 260, 394⟩

/-- The code of OP_RIPEMD160. -/
theorem ripemd_code (run : TextAccess p btcdRV64OpRipemd160Base btcdRV64OpRipemd160.size) :
    DigestCode p btcdRV64OpRipemd160Base btcdRV64OpRipemd160 ripemdLayout btcdRV64DigestTypeBase
      btcdRV64Ripemd160Base := by
  digest_twenty btcdRV64OpRipemd160 btcdRV64OpRipemd160Base

/-- The code of OP_HASH160. -/
theorem hash160_code (run : TextAccess p btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size) :
    DigestCode p btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160 ripemdLayout
      btcdRV64DigestTypeBase btcdRV64Hash160Base := by
  digest_twenty btcdRV64OpcodeHash160 btcdRV64OpcodeHash160Base

end BtcLean.Impl.ISA.RV64.Digest
