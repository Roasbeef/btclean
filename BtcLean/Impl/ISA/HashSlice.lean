import BtcLean.Impl.ISA.RV64.Access
import BtcLean.Impl.ISA.ShaReply

/-!
  # A Go slice that holds a hash

  The options of the BIP341 signature hash refer to the hash of the annex and
  to the leaf hash through slices of 32 bytes.

  Checked claims:
  * The slice depends only on its header and on the bytes of the hash.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)

/-- The slice header at `a` describes a hash of 32 bytes. -/
structure HashSlice (P : Word → Prop) (m : Memory) (a : Word) (hash : List UInt8) : Prop where
  /-- The length is 32. -/
  size : readLE m (a + 8) 8 = 32
  /-- The slice has room for the hash. -/
  room : 32 ≤ (readLE m (a + 16) 8).toNat
  /-- The hash lies in permitted memory. -/
  span : Span P (readLE m a 8) 32
  /-- The bytes of the hash. -/
  bytes : ShaReply.argument m (readLE m a 8) 32 = hash

variable {P : Word → Prop} {m heap : Memory} {a : Word} {hash : List UInt8}

/-- A read keeps its value if its bytes do. -/
theorem read_kept {n : Nat} (same : ∀ x, P x → heap x = m x) (span : Span P a n) :
    readLE heap a n = readLE m a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih ⟨by have := span.1; omega, fun i hi => span.2 i (by omega)⟩]
    exact congrArg (fun b : BitVec 8 => readLE m a n ||| (b.zeroExtend 64 <<< (8 * n)))
      (same _ (span.2 n (Nat.lt_succ_self n)))

/-- The slice of a hash stays valid if its bytes do. -/
theorem HashSlice.kept (h : HashSlice P m a hash) (same : ∀ x, P x → heap x = m x)
    (header : Span P a 24) : HashSlice P heap a hash := by
  have ptr : readLE heap a 8 = readLE m a 8 :=
    read_kept same (by simpa using header.field 0 8 (by decide))
  refine ⟨(read_kept same (header.field 8 8 (by decide))).trans h.size,
    (read_kept same (header.field 16 8 (by decide)) ▸ h.room), by rw [ptr]; exact h.span, ?_⟩
  rw [ptr, ← h.bytes]
  unfold ShaReply.argument
  congr 1
  funext j
  exact congrArg UInt8.ofBitVec (same _ (h.span.2 j j.isLt))

end BtcLean.Impl.ISA.Taproot
