import BtcLean.Impl.ISA.Core.ShaBlocks
import BtcLean.Impl.ISA.Direct
import BtcLean.Impl.ISA.ShaReply
import BtcLean.Impl.ISA.Reflect.Reverse

/-!
  # The words of a SHA-256 message in memory

  The compression loop reads 64 bytes for each block. Each four bytes are a
  big-endian word.

  Checked claims:

  * a word of a block is the reversed little-endian word in memory
  * the loop over the blocks computes the state after all blocks
-/

namespace BtcLean.Impl.ISA.Core.Sha

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Reflect (reverse)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Sha256

/-- The state after the first blocks of a message with the given words. -/
def progress (state words : Array UInt32) (i : Nat) : Array UInt32 :=
  (List.range i).foldl (fun s b => compress s (block words b)) state

/-- One more block. -/
theorem progress_succ (state words : Array UInt32) (i : Nat) :
    progress state words (i + 1) = compress (progress state words i) (block words i) := by
  rw [progress, List.range_succ, List.foldl_append]
  rfl

/-- The state after all blocks. -/
theorem progress_all (state : Array UInt32) (bytes : List UInt8) :
    progress state (toWords bytes.toArray) (bytes.length / 64) = rounds state bytes := rfl

/-- The chaining state has eight words. -/
theorem progress_size {state words : Array UInt32} (size : state.size = 8) (i : Nat) :
    (progress state words i).size = 8 := by
  cases i with
  | zero => exact size
  | succ i =>
    rw [progress_succ]
    rfl

private theorem fill (f : Nat → UInt32) (n : Nat) (a : Array UInt32) :
    ((List.range n).foldl (fun v j => v.setIfInBounds j (f j)) a).size = a.size ∧
      ∀ j < n, j < a.size →
        ((List.range n).foldl (fun v j => v.setIfInBounds j (f j)) a)[j]! = f j := by
  induction n with
  | zero => exact ⟨rfl, fun j lt => absurd lt (Nat.not_lt_zero j)⟩
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    refine ⟨(Array.size_setIfInBounds ..).trans ih.1, fun j lt inside => ?_⟩
    rw [List.foldl_cons, List.foldl_nil,
      getElem!_pos _ _ (by rw [Array.size_setIfInBounds, ih.1]; exact inside),
      Array.getElem_setIfInBounds (by rw [ih.1]; exact inside)]
    split
    · congr 1
    · rw [← ih.2 j (by omega) inside, getElem!_pos _ _ (by rw [ih.1]; exact inside)]

/-- A block has sixteen words. -/
theorem block_size (words : Array UInt32) (b : Nat) : (block words b).size = 16 :=
  (fill _ 16 _).1.trans Array.size_replicate

/-- The words of a block are consecutive words of the message. -/
theorem block_word (words : Array UInt32) (b : Nat) {j : Nat} (lt : j < 16) :
    (block words b)[j]! = words[16 * b + j]! :=
  (fill (fun j => words[16 * b + j]!) 16 _).2 j lt (by rwa [Array.size_replicate])

private theorem toWords_at (bytes : List UInt8) {i : Nat} (lt : i < bytes.length / 4) :
    (toWords bytes.toArray)[i]! =
      beWord bytes[4 * i] bytes[4 * i + 1] bytes[4 * i + 2] bytes[4 * i + 3] := by
  rw [getElem!_pos _ _ (by simpa [toWords] using lt)]
  simp (disch := omega) [toWords]

/-- A word of a block in memory. -/
theorem message_word (m : Memory) (src len : Word) {b j : Nat} (lt : j < 16)
    (inside : 64 * (b + 1) ≤ len.toNat) :
    (block (toWords (ShaReply.argument m src len).toArray) b)[j]!.toBitVec =
      reverse ((readLE m (src + word (64 * b + 4 * j)) 4).truncate 32) := by
  have size : (ShaReply.argument m src len).length = len.toNat := by simp [ShaReply.argument]
  rw [block_word _ _ lt, toWords_at _ (by rw [size]; omega)]
  have at_ (k : Nat) : src + word (4 * (16 * b + j) + k) =
      src + word (64 * b + 4 * j) + word k := by
    rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]
    congr 2
    omega
  simp only [ShaReply.argument, List.getElem_ofFn, at_, readLE]
  have at0 := at_ 0
  rw [Nat.add_zero] at at0
  rw [at0]
  simp only [word]
  generalize m _ = b0
  generalize m _ = b1
  generalize m _ = b2
  generalize m _ = b3
  simp only [beWord, reverse]
  bv_decide

end BtcLean.Impl.ISA.Core.Sha
