import BtcLean.Impl.Btcd.RiscV.Machine

/-!
  # The two kinds of Go writers that btcd's wire writers get

  The legacy and the BIP143 signature hashes write into a SHA-256 digest. The
  Taproot code writes into a bytes.Buffer.
-/

namespace BtcLean.Impl.ISA.Wire

/-- What stands behind an io.Writer. -/
inductive Sink
  /-- A SHA-256 digest. -/
  | digest
  /-- A bytes.Buffer. A write takes at most `fee` from the heap, and the buffer
  holds at most `most` bytes. -/
  | buffer (fee most : Nat)

namespace Sink

/-- What one write takes from the heap. -/
def fee : Sink → Nat
  | .digest => 0
  | .buffer fee _ => fee

/-- A message of `n` bytes is short enough. -/
def Fits : Sink → Nat → Prop
  | .digest, n => n < 2 ^ 61
  | .buffer _ most, n => n ≤ most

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

end BtcLean.Impl.ISA.Wire
