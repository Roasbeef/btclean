import BtcLean.Crypto.Sha256Stream
import BtcLean.Impl.ISA.HashInitial
import BtcLean.Impl.ISA.ShaReply

/-!
  # The in-memory SHA-256 stream

  The hash state consists of eight 32-bit little-endian words followed by
  a 64-byte block buffer, two 64-bit counts and a SHA-224 selector. The
  predicate leaves inactive buffer bytes and record padding unconstrained.

  Checked claims:
  * The reset record represents the empty stream.
  * Disjoint writes preserve the stream.
  * Finalizing the stored words, prefix and total length yields the independent digest.
-/

namespace BtcLean.Impl.ISA.ShaStream

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m heap : Memory} {ptr src len base : Word} {bytes input : List UInt8} {size : Nat}

/-- The 120-byte receiver represents the accumulated SHA-256 input. -/
structure At (m : Memory) (ptr : Word) (bytes : List UInt8) : Prop where
  /-- The total fits in the receiver's unsigned byte count. -/
  bound : bytes.length < 2 ^ 64
  /-- The eight words store the result of compressing all complete blocks. -/
  limbs : ∀ j : Fin 8, (readLE m (ptr + word (4 * j.val)) 4).truncate 32 =
    (Sha256.running bytes)[j.val]!.toBitVec
  /-- The block buffer starts with the bytes not yet compressed. -/
  tail : ∀ j (hj : j < (Sha256.pending bytes).length),
    m (ptr + 32 + word j) = (Sha256.pending bytes)[j].toBitVec
  /-- The first counter records the number of buffered bytes. -/
  used : readLE m (ptr + 96) 8 = word (Sha256.pending bytes).length
  /-- The second counter records the total number of bytes supplied so far. -/
  total : readLE m (ptr + 104) 8 = word bytes.length
  /-- The selector names SHA-256. -/
  variant : m (ptr + 112) = 0

private theorem zero_read (start : Word) (n : Nat)
    (zero : ∀ j, j < n → m (start + word j) = 0) :
    readLE m start n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, ih (fun i hi => zero i (by omega))]
    simp only [word] at zero
    rw [zero n (by omega)]
    simp

/-- The initial digest record represents no input bytes. -/
theorem At.of_initial (h : HashInitial m ptr) : At m ptr [] := by
  have clear (k : Nat) (lo : 32 ≤ k) (hi : k + 8 ≤ 120) :
      readLE m (ptr + word k) 8 = 0 := by
    apply zero_read
    intro j hj
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    exact h.2 _ (by omega) (by omega)
  exact ⟨by decide, by rw [Sha256.running_nil]; exact h.1, by simp [Sha256.pending],
    clear 96 (by decide) (by decide), clear 104 (by decide) (by decide),
    h.2 112 (by decide) (by decide)⟩

/-- A write disjoint from the receiver preserves its stream. -/
theorem At.after (h : At m ptr bytes) (writes : Framed m heap base size)
    (apart : DisjointRead base size ptr 120) : At heap ptr bytes := by
  have same (off k : Nat) (fit : off + k ≤ 120) := writes _ _ (apart.field off k fit)
  refine ⟨h.bound, fun j => (congrArg (BitVec.truncate 32)
    (same (4 * j.val) 4 (by omega))).trans (h.limbs j), ?_,
    (same 96 8 (by decide)).trans h.used, (same 104 8 (by decide)).trans h.total,
    (writes.byte apart (show 112 < 120 by decide)).trans h.variant⟩
  intro j hj
  exact (writes.byte (apart.field 32 64 (by decide)) (hj.trans (Sha256.pending_lt bytes))).trans
    (h.tail j hj)

/-- Read the eight stored little-endian chaining words in order. -/
def words (m : Memory) (ptr : Word) : Array UInt32 :=
  Array.ofFn fun j : Fin 8 => UInt32.ofBitVec ((readLE m (ptr + word (4 * j.val)) 4).truncate 32)

/-- Read the measured pending prefix of the block buffer. -/
def buffered (m : Memory) (ptr : Word) : List UInt8 :=
  ShaReply.argument m (ptr + 32) (readLE m (ptr + 96) 8)

/-- Decoding the recorded words yields the running state. -/
theorem At.words (h : At m ptr bytes) : words m ptr = Sha256.running bytes := by
  apply Array.ext
  · simp [ShaStream.words, Sha256.running_size]
  intro j hj hk
  have lt : j < 8 := by simpa [ShaStream.words] using hj
  have limb := h.limbs ⟨j, lt⟩
  rw [getElem!_pos (Sha256.running bytes) j hk] at limb
  simp only [ShaStream.words, Array.getElem_ofFn, limb, UInt32.ofBitVec_toBitVec]

/-- Only the occupied bytes of the block buffer contribute to the next block. -/
theorem At.buffered (h : At m ptr bytes) : buffered m ptr = Sha256.pending bytes :=
  ShaReply.reads h.used ((Sha256.pending_lt bytes).trans (by decide)) h.tail

/-- Finalize the stored state from the recorded byte count and pending prefix. -/
def finish (m : Memory) (ptr : Word) : List UInt8 :=
  Sha256.stateBytes (Sha256.absorb (words m ptr)
    (buffered m ptr ++ Sha256.padding (readLE m (ptr + 104) 8).toNat))

/-- Finalizing the stored stream yields Lean's hash of the full message. -/
theorem At.finish (h : At m ptr bytes) : finish m ptr = Sha256.sha256 bytes := by
  rw [ShaStream.finish, h.words, h.buffered, h.total, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h.bound, Sha256.sha256_eq_running]

end BtcLean.Impl.ISA.ShaStream
