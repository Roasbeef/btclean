import BtcLean.Crypto.Secp256k1.Ecdsa
import BtcLean.Impl.ISA.GoStack
import BtcLean.Impl.ISA.RV64.DeletionState
import BtcLean.Impl.ISA.RV64.DoubleHash
import BtcLean.Impl.ISA.LegacyCheckImages

/-!
  # The addresses of one RV64 ECDSA call

  The same addresses serve the verification and the two parse calls before it.
-/

namespace BtcLean.Impl.ISA.RV64.Ecdsa

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The addresses of one call. -/
structure Call where
  /-- The caller's stack pointer. -/
  sp : Word
  /-- The current goroutine. -/
  thread : Word
  /-- The return link. -/
  back : Word

/-- The stack area of the call: the private stack below the caller, the
caller's link and nine argument slots. -/
def Call.area (c : Call) (V : Service) : StackArea := ⟨c.sp, V.depth, 80⟩

end BtcLean.Impl.ISA.RV64.Ecdsa
