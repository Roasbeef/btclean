import BtcLean.Impl.ISA.Core.LegacyCaller
import BtcLean.Impl.ISA.RV64.VerifyLegacyLoader
import BtcLean.Impl.ISA.RV64.VerifyKeyHashImage

/-!
  # The selected RV64 transaction alongside the signature hash code

  The fixed segments include the hash routine. Between these segments
  the caller supplies both the checker fields and the transaction. The
  protected bytes retained by the interpreter cover both intervals.

  Checked claims:
  * The split memory for the selected caller is the concrete legacy loader.
  * The selected transaction stays available wherever the static image holds.
  * The linked signature hash routine remains mapped and executable.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Core.Legacy (caller image)
open VerifySequencePool (permissions)
open VerifySequenceFixture (executable imageIndex)

set_option maxRecDepth 32768

variable {hash : List UInt8} {m : Memory} {tx : Tx} {i : Nat} {coin : Coin}

/-- Selecting the caller before loading the script produces the same
initial memory as installing the pinned split loader over this transaction. -/
theorem caller_memory (tx : Tx) (i : Nat) (coin : Coin) (sig pk : List UInt8) :
    memory (supplied := caller tx i coin) sig pk = memoryWith (image tx.body i coin) sig pk :=
  rfl

/-- Every checker field and transaction byte retains its initial value
in the protected image at the selected call. -/
theorem ImageAt.keepsCaller (h : ImageAt (supplied := caller tx i coin) hash m)
    (size : hash.length = 20) : Tokenizer.Keeps Core.Legacy.region (image tx.body i coin) m := by
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172])).length ≤ 10000 := by simp [size]
  have original := Core.Legacy.caller_kept tx i coin (legacySpace small)
  intro a inside
  have fixed : staticByte a := by
    unfold Core.Legacy.region at inside
    unfold staticByte
    omega
  exact (h a fixed).trans (original a inside)

/-- The linked SignatureHash instructions are mapped and executable
in the very image preserved by the caller. -/
theorem ImageAt.signatureHash [supplied : Core.CallerMemory (BitVec 64)]
    (h : ImageAt hash m) (size : hash.length = 20) :
    Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m ∧
    TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size :=
  ⟨h.mapped size (imageIndex coreRV64SignatureHashBase) rfl (by decide +kernel),
    executable .signatureHash (by decide +kernel)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
