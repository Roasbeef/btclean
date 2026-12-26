import BtcLean.Impl.Btcd.RiscV.Machine
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.SegwitImages

/-!
  # The two kinds of Go writers that btcd's wire writers get on x86-64

  The legacy and the BIP143 signature hashes write into a SHA-256 digest. The
  Taproot code writes into a bytes.Buffer.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages

/-- What stands behind an io.Writer. -/
inductive Sink
  /-- A SHA-256 digest. -/
  | digest
  /-- A bytes.Buffer that was allocated after the memory `base`. A write takes
  at most `fee` from the heap, and the buffer holds at most `most` bytes. -/
  | buffer (fee most : Nat) (base : Memory)

namespace Sink

/-- The linked address of the Write method. -/
def entry : Sink → Word
  | .digest => btcdAMD64ShaWriteBase
  | .buffer .. => btcdAMD64BufferWriteBase

/-- What one write takes from the heap. -/
def fee : Sink → Nat
  | .digest => 0
  | .buffer fee _ _ => fee

/-- A message of `n` bytes is short enough. -/
def Fits : Sink → Nat → Prop
  | .digest, n => n < 2 ^ 61
  | .buffer _ most _, n => n ≤ most

/-- The Write method lies at a canonical address. -/
theorem entry_low (k : Sink) : k.entry.toNat < 2 ^ 47 := by
  unfold entry
  split <;> decide

/-- A shorter message also fits. -/
theorem Fits.le {k : Sink} {n l : Nat} (h : k.Fits n) (le : l ≤ n) : k.Fits l := by
  unfold Fits at h ⊢
  split at h <;> omega

/-- A digest takes nothing from the heap. -/
theorem free {k : Sink} (plain : k = .digest) : k.fee = 0 := by
  rw [plain]
  rfl

/-- The only bound of a digest is the size of its counter. -/
theorem wide {k : Sink} {n : Nat} (plain : k = .digest) (small : n < 2 ^ 61) : k.Fits n := by
  rw [plain]
  exact small

end Sink

end BtcLean.Impl.ISA.X86.Wire
