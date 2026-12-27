import BtcLean.Impl.ISA.Core.ShaCopy
import BtcLean.Impl.ISA.Core.ShortHashPieces
import BtcLean.Impl.ISA.Core.ShortHashWords

/-!
  # The digest records of SHA-1 and RIPEMD-160 in Go

  Both records have five chaining words, a buffer of 64 bytes, the number of
  bytes in the buffer and the number of all bytes. The methods compress full
  blocks and keep the rest in the buffer. In between, the two counts of the
  record do not fit the bytes that the state already covers.

  Checked claims:
  * The bytes of the hash are found word by word.
  * A copy into the buffer adds bytes to the state if no block becomes full.
  * The block function adds the bytes of full blocks to the state.
  * The chaining words after the padded message are the digest.
-/

namespace BtcLean.Impl.ISA.GoShortDigest

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.Sha (slice slice_get slice_length slice_add slice_changes complete
  pending pending_length complete_append pending_append complete_short pending_short
  complete_full pending_full)
open BtcLean.Impl.ISA.Core.ShortHash (chaining chaining_changes padding_length)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The chaining words and the buffer of the digest at `d` cover the message. -/
structure Held (h : ShortHash) (m : Memory) (d : Word) (msg : List UInt8) : Prop where
  /-- The chaining words after all full blocks. -/
  words : chaining m d = h.rounds h.initial (complete msg)
  /-- The bytes after the full blocks. -/
  tail : slice m (d + 20#64) (msg.length % 64) = pending msg

variable {h : ShortHash} {m heap : Memory} {d : Word} {msg input : List UInt8}

private theorem complete_whole (msg : List UInt8) : (complete msg).length % 64 = 0 := by
  rw [complete, List.length_take]
  omega

/-- The initial chaining words cover the empty message. -/
theorem Held.initial (words : ∀ i < 5, (readLE m (d + word (4 * i)) 4).truncate 32 =
    h.initial[i]!.toBitVec) : Held h m d [] := by
  have size : h.initial.size = 5 := by cases h <;> rfl
  refine ⟨?_, rfl⟩
  change chaining m d = h.initial
  refine Array.ext (by simp [chaining, size]) fun i lt lt' => ?_
  have := words i (size ▸ lt')
  rw [getElem!_pos h.initial i lt'] at this
  simpa [chaining] using congrArg UInt32.ofBitVec this

/-- The bytes in the buffer do not fill a block. -/
theorem Held.short (held : Held h m d msg) (small : msg.length % 64 + input.length < 64)
    (words : chaining heap d = chaining m d)
    (old : slice heap (d + 20#64) (msg.length % 64) = slice m (d + 20#64) (msg.length % 64))
    (new : slice heap (d + 20#64 + BitVec.ofNat 64 (msg.length % 64)) input.length = input) :
    Held h heap d (msg ++ input) := by
  have len : (pending msg ++ input).length < 64 := by
    rw [List.length_append, pending_length]
    exact small
  constructor
  · rw [words, held.words, complete_append, complete_short len, List.append_nil]
  · rw [pending_append, pending_short len, List.length_append, show
      (msg.length + input.length) % 64 = msg.length % 64 + input.length by omega, slice_add, old,
      held.tail]
    exact congrArg _ new

/-- The bytes in the buffer and the new ones are full blocks. -/
theorem Held.full (held : Held h m d msg) (whole : (msg.length + input.length) % 64 = 0)
    (words : chaining heap d =
      h.rounds (chaining m d) (slice m (d + 20#64) (msg.length % 64) ++ input)) :
    Held h heap d (msg ++ input) := by
  have full : (pending msg ++ input).length % 64 = 0 := by
    rw [List.length_append, pending_length]
    omega
  constructor
  · rw [words, held.tail, held.words, complete_append, complete_full full,
      Core.ShortHash.rounds_append _ _ _ _ (complete_whole msg)]
  · rw [pending_append, pending_full full, List.length_append, whole]
    rfl

/-- The state after changes behind the bytes in the buffer. -/
theorem Held.behind {qs : List (Word × Nat)} (held : Held h m d msg) (keep : Changes qs m heap)
    (one : Clear qs d 20) (two : Clear qs (d + 20#64) (msg.length % 64)) : Held h heap d msg :=
  ⟨(chaining_changes keep one).trans held.words, (slice_changes keep two).trans held.tail⟩

/-- The state after changes elsewhere. -/
theorem Held.changes {qs : List (Word × Nat)} (held : Held h m d msg) (keep : Changes qs m heap)
    (gap : Clear qs d 84) : Held h heap d msg := by
  have small : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  refine held.behind keep (fun r mem i lt => gap r mem i (by omega)) ?_
  exact gap.field 20 _ (by omega)

/-- A copy of the chaining words and the buffer covers the same message. -/
theorem Held.copy {a : Word} (held : Held h m d msg)
    (same : ∀ i < 84, heap (a + word i) = m (d + word i)) : Held h heap a msg := by
  have small : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  have byte (off i : Nat) (lt : off + i < 84) :
      heap (a + word off + word i) = m (d + word off + word i) := by
    have := same (off + i) lt
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at this
  refine ⟨held.words ▸ ?_, held.tail ▸ ?_⟩
  · refine Array.ext (by simp [chaining]) fun i lt lt' => ?_
    have lt : i < 5 := by simpa [chaining] using lt
    simp only [chaining, Array.getElem_ofFn]
    rw [Core.Sha.read_moved fun j small => byte (4 * i) j (by omega)]
  · exact Core.Sha.slice_congr fun i lt => byte 20 i (by omega)

/-- The chaining words after the padded message are the digest. -/
theorem Held.digest (held : Held h m d (msg ++ h.padding msg.length)) :
    h.unpack (chaining m d) = h.digest msg := by
  have full : (pending msg ++ h.padding msg.length).length % 64 = 0 := by
    have := padding_length h msg.length
    rw [List.length_append, pending_length]
    omega
  rw [held.words, complete_append, complete_full full,
    Core.ShortHash.rounds_append _ _ _ _ (complete_whole msg), Core.ShortHash.resume]

/-- Two ranges with the same bytes. -/
theorem slice_bytes {m out : Memory} {a b : Word} {n : Nat}
    (same : ∀ i < n, readLE out (a + BitVec.ofNat 64 i) 1 = readLE m (b + BitVec.ofNat 64 i) 1) :
    slice out a n = slice m b n :=
  Core.Sha.slice_congr fun i lt => by
    rw [Core.Sha.byte_read out, Core.Sha.byte_read m]
    exact congrArg _ (same i lt)

/-- The first bytes of a hash and four more. -/
theorem words_next {old : Memory} {a : Word} {i : Nat} (lt : i < 5)
    (first : slice m a (4 * i) = (h.unpack (chaining old d)).take (4 * i))
    (keep : Changes [(a + word (4 * i), 4)] m heap)
    (next : slice heap (a + word (4 * i)) 4 =
      h.bytes (UInt32.ofBitVec ((readLE old (d + word (4 * i)) 4).setWidth 32))) :
    slice heap a (4 * (i + 1)) = (h.unpack (chaining old d)).take (4 * (i + 1)) := by
  have same : slice heap a (4 * i) = slice m a (4 * i) := by
    refine Core.Sha.slice_congr fun j lt' => keep _ (List.forall_mem_singleton.mpr ?_)
    dsimp only [word]
    bv_omega
  rw [Nat.mul_succ, slice_add, next, same, first, ← Core.ShortHash.chaining_get old d lt]
  cases h <;> interval_cases i <;> rfl

end BtcLean.Impl.ISA.GoShortDigest
