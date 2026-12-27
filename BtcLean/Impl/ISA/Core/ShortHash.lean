import BtcLean.Crypto.Ripemd160
import BtcLean.Crypto.Sha1
import BtcLean.Impl.ISA.Core.ShaPadding

/-!
  # Core's two hashes with twenty-byte digests

  SHA-1 and RIPEMD-160 have five chaining words and blocks of 64 bytes.
  Core's classes for them have the same layout and the same three methods.
  The two hashes differ in the compression function, the byte order and the
  padding.

  Write compresses the whole blocks of a message. Finalize resumes with the
  remainder and the padding.

  Checked claims:
  * `rounds_append`: whole blocks can be processed first.
  * `resume`: the state after the whole blocks and the remainder determine
    the digest of the message.
-/

namespace BtcLean.Impl.ISA.Core

/-- A hash with a digest of twenty bytes. -/
inductive ShortHash where
  /-- RIPEMD-160. -/
  | ripemd160
  /-- SHA-1. -/
  | sha1
  deriving DecidableEq

namespace ShortHash

open BtcLean.Impl.ISA.Core.Sha (complete pending pending_length)

variable (h : ShortHash)

/-- The digest of a message. -/
def digest : ShortHash → List UInt8 → List UInt8
  | .ripemd160 => Ripemd160.ripemd160
  | .sha1 => Sha1.sha1

/-- A digest has twenty bytes. -/
theorem digest_length (msg : List UInt8) : (h.digest msg).length = 20 := by
  cases h
  · exact Ripemd160.ripemd160_length msg
  · exact Sha1.sha1_length msg

/-- The words before the first block. -/
def initial : ShortHash → Array UInt32
  | .ripemd160 => Ripemd160.initialHash
  | .sha1 => Sha1.initialHash

/-- The compression of one block. -/
def compress : ShortHash → Array UInt32 → Array UInt32 → Array UInt32
  | .ripemd160 => Ripemd160.compress
  | .sha1 => Sha1.compress

/-- The words of a byte string. -/
def words : ShortHash → List UInt8 → Array UInt32
  | .ripemd160, bytes => Ripemd160.toWords bytes.toArray
  | .sha1, bytes => Sha256.toWords bytes.toArray

/-- One word of four bytes. -/
def pack : ShortHash → UInt8 → UInt8 → UInt8 → UInt8 → UInt32
  | .ripemd160 => Ripemd160.leWord
  | .sha1 => Sha256.beWord

/-- The bytes of the digest in the final words. -/
def unpack : ShortHash → Array UInt32 → List UInt8
  | .ripemd160 => Ripemd160.stateBytes
  | .sha1 => Sha1.stateBytes

/-- What follows a message of `n` bytes in its last blocks. -/
def padding : ShortHash → Nat → List UInt8
  | .ripemd160, n => 0x80 :: List.replicate ((64 - (n + 9) % 64) % 64) (0 : UInt8) ++
      (Sha256.word64Bytes (UInt64.ofNat (n * 8))).reverse
  | .sha1, n => Sha.padding n

/-- The sixteen words of the block `b`. -/
def block (words : Array UInt32) (b : Nat) : Array UInt32 :=
  (List.range 16).foldl (fun v j => v.setIfInBounds j words[16 * b + j]!)
    (Array.replicate 16 0)

/-- The state after all whole blocks of `bytes`. -/
def rounds (state : Array UInt32) (bytes : List UInt8) : Array UInt32 :=
  (List.range (bytes.length / 64)).foldl (fun s i => h.compress s (block (h.words bytes) i)) state

/-- Four bytes make a word. -/
theorem words_size (bytes : List UInt8) : (h.words bytes).size = bytes.length / 4 := by
  cases h
  · simp [words, Ripemd160.toWords]
  · simp [words, Sha256.toWords]

/-- A word consists of four consecutive bytes. -/
theorem words_at (bytes : List UInt8) (i : Nat) (hi : i < bytes.length / 4) :
    (h.words bytes)[i]! =
      h.pack bytes[4 * i] bytes[4 * i + 1] bytes[4 * i + 2] bytes[4 * i + 3] := by
  rw [getElem!_pos _ _ (by rw [words_size]; exact hi)]
  cases h
  · simp (disch := omega) [words, pack, Ripemd160.toWords]
  · simp (disch := omega) [words, pack, Sha256.toWords]

/-- The digest comes from the state after the padded message. -/
private theorem rounds_pad (msg : List UInt8) :
    h.unpack (h.rounds h.initial (msg ++ h.padding msg.length)) = h.digest msg := by
  cases h
  · have pad : msg ++ ShortHash.ripemd160.padding msg.length = Ripemd160.pad msg := by
      simp only [padding, Ripemd160.pad, List.append_assoc]
    have size := words_size .ripemd160 (Ripemd160.pad msg)
    rw [pad]
    simp only [words] at size
    simp [rounds, block, digest, unpack, initial, compress, words, Ripemd160.ripemd160,
      Ripemd160.ripemd160State, size, Nat.div_div_eq_div_mul, List.range_eq_range']
  · have pad : msg ++ ShortHash.sha1.padding msg.length = Sha256.pad msg := by
      simp only [padding, Sha.padding, Sha256.pad, List.append_assoc]
    have size := words_size .sha1 (Sha256.pad msg)
    rw [pad]
    simp only [words] at size
    simp [rounds, block, digest, unpack, initial, compress, words, Sha1.sha1, Sha1.sha1State,
      size, Nat.div_div_eq_div_mul, List.range_eq_range']

/-- The state keeps its five words. -/
theorem rounds_size {state : Array UInt32} (size : state.size = 5) (bytes : List UInt8) :
    (h.rounds state bytes).size = 5 := by
  unfold rounds
  generalize List.range (bytes.length / 64) = indices
  induction indices generalizing state with
  | nil => exact size
  | cons i is ih => exact ih (by cases h <;> rfl)

private theorem sameFold {α : Type} {f g : α → Nat → α} {xs : List Nat}
    (same : ∀ i ∈ xs, ∀ s, f s i = g s i) (init : α) : xs.foldl f init = xs.foldl g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.foldl_cons, same i (by simp)]
    exact ih (fun j hj => same j (by simp [hj])) _

private theorem left (a b : List UInt8) (i : Nat) (hi : i < a.length / 64) :
    block (h.words (a ++ b)) i = block (h.words a) i := by
  apply sameFold
  intro j hj s
  have lt := List.mem_range.mp hj
  rw [words_at _ _ _ (by rw [List.length_append]; omega), words_at _ _ _ (by omega)]
  simp (disch := omega) [List.getElem_append_left]

private theorem right (a b : List UInt8) (full : a.length % 64 = 0) (i : Nat)
    (hi : i < b.length / 64) :
    block (h.words (a ++ b)) (a.length / 64 + i) = block (h.words b) i := by
  apply sameFold
  intro j hj s
  have lt := List.mem_range.mp hj
  rw [words_at _ _ _ (by rw [List.length_append]; omega), words_at _ _ _ (by omega)]
  have offset : 4 * (16 * (a.length / 64 + i) + j) = a.length + 4 * (16 * i + j) := by omega
  simp (disch := omega) [offset, Nat.add_assoc, List.getElem_append_right]

/-- Whole blocks can be processed first. -/
theorem rounds_append (state : Array UInt32) (a b : List UInt8)
    (full : a.length % 64 = 0) :
    h.rounds state (a ++ b) = h.rounds (h.rounds state a) b := by
  simp only [rounds, List.length_append, show (a.length + b.length) / 64 =
      a.length / 64 + b.length / 64 by omega, List.range_add, List.foldl_append, List.foldl_map]
  have first := sameFold (xs := List.range (a.length / 64))
    (f := fun s i => h.compress s (block (h.words (a ++ b)) i))
    (g := fun s i => h.compress s (block (h.words a) i))
    (fun i hi s => congrArg (h.compress s) (left h a b i (List.mem_range.mp hi))) state
  rw [first]
  apply sameFold
  exact fun i hi s => congrArg (h.compress s) (right h a b full i (List.mem_range.mp hi))

/-- The state after the whole blocks of a message, its remainder and its
length give the digest. -/
theorem resume (msg : List UInt8) :
    h.unpack (h.rounds (h.rounds h.initial (complete msg))
      (pending msg ++ h.padding msg.length)) = h.digest msg := by
  have full : (complete msg).length % 64 = 0 := by
    rw [complete, List.length_take]
    omega
  rw [← rounds_append _ _ _ _ full, ← List.append_assoc, complete, pending,
    List.take_append_drop, rounds_pad]

end ShortHash

end BtcLean.Impl.ISA.Core
