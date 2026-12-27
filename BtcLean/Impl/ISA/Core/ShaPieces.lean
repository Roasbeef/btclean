import BtcLean.Impl.ISA.Core.ShaChanges
import BtcLean.Impl.ISA.Core.ShaAppend

/-!
  # Core's SHA-256 Write in pieces

  Write first fills a started block, then compresses the full blocks of the
  input and keeps the rest in the buffer. Each piece takes in some bytes. The
  description only uses the memory of the context, so it also holds for a
  context without a known message.

  Checked claims:
  * Two pieces in a row take in both inputs.
  * A piece that ends at a block boundary leaves an empty buffer.
  * A piece that does not fill the block only extends the buffer.
  * If a context represents a message, it represents the longer message after
    the piece.
-/

namespace BtcLean.Impl.ISA.Core.Sha

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Tokenizer (word)
open BtcLean.Sha256

variable {m heap out : Memory} {ctx : Word} {a b bytes : List UInt8}

/-- The `n` bytes at `x`. -/
def slice (m : Memory) (x : Word) (n : Nat) : List UInt8 :=
  List.ofFn fun i : Fin n => UInt8.ofBitVec (m (x + word i))

/-- The number of bytes that wait in the buffer. -/
def waiting (m : Memory) (ctx : Word) : Nat := (readLE m (ctx + 96) 8).toNat % 64

/-- The context in `heap` is the one in `m` after it took in the input. -/
structure Taken (m heap : Memory) (ctx : Word) (input : List UInt8) : Prop where
  /-- The full blocks are compressed. -/
  state : chaining heap ctx = rounds (chaining m ctx) (complete (bufferedBytes m ctx ++ input))
  /-- The bytes are counted. -/
  count : readLE heap (ctx + 96) 8 = readLE m (ctx + 96) 8 + word input.length
  /-- The rest is in the buffer. -/
  buffer : bufferedBytes heap ctx = pending (bufferedBytes m ctx ++ input)

/-- The length of a slice. -/
@[simp] theorem slice_length (m : Memory) (x : Word) (n : Nat) : (slice m x n).length = n :=
  List.length_ofFn

/-- A byte of a slice. -/
theorem slice_get (m : Memory) (x : Word) {n i : Nat} (lt : i < (slice m x n).length) :
    (slice m x n)[i].toBitVec = m (x + word i) := by
  simp [slice]

/-- Slices with the same bytes are equal. -/
theorem slice_congr {x y : Word} {n : Nat} (h : ∀ i < n, heap (x + word i) = m (y + word i)) :
    slice heap x n = slice m y n := by
  simp only [slice]
  congr 1
  funext i
  rw [h i i.isLt]

/-- A slice splits at every offset. -/
theorem slice_add (m : Memory) (x : Word) (n k : Nat) :
    slice m x (n + k) = slice m x n ++ slice m (x + word n) k := by
  apply List.ext_getElem (by simp)
  intro i one two
  rw [List.getElem_append]
  split
  · simp [slice]
  · rename_i h
    simp only [slice_length] at h
    simp only [slice, List.getElem_ofFn, List.length_ofFn]
    rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)]

/-- The argument of a call is a slice. -/
theorem argument_slice (m : Memory) (x len : Word) :
    ShaReply.argument m x len = slice m x len.toNat := rfl

/-- The waiting bytes. -/
theorem buffered_slice (m : Memory) (ctx : Word) :
    bufferedBytes m ctx = slice m (ctx + 32) (waiting m ctx) := by
  rw [bufferedBytes, argument_slice, word, BitVec.toNat_ofNat, waiting]
  congr 1
  omega

/-- No blocks leave the state alone. -/
theorem rounds_nil (s : Array UInt32) : rounds s [] = s := rfl

/-- A whole number of blocks is complete. -/
theorem complete_full {l : List UInt8} (full : l.length % 64 = 0) : complete l = l :=
  List.take_of_length_le (by omega)

/-- Nothing remains of a whole number of blocks. -/
theorem pending_full {l : List UInt8} (full : l.length % 64 = 0) : pending l = [] :=
  List.drop_eq_nil_of_le (by omega)

/-- Less than a block has no complete part. -/
theorem complete_short {l : List UInt8} (short : l.length < 64) : complete l = [] := by
  rw [complete, Nat.div_eq_of_lt short]
  rfl

/-- Less than a block waits as a whole. -/
theorem pending_short {l : List UInt8} (short : l.length < 64) : pending l = l := by
  rw [pending, Nat.div_eq_of_lt short]
  rfl

/-- An untouched context took in nothing. -/
theorem Taken.none (m : Memory) (ctx : Word) : Taken m m ctx [] := by
  have short : (bufferedBytes m ctx).length < 64 := by
    rw [buffered_slice, slice_length]
    exact Nat.mod_lt _ (by decide)
  refine ⟨?_, (BitVec.add_zero _).symm, ?_⟩
  · rw [List.append_nil, complete_short short, rounds_nil]
  · rw [List.append_nil, pending_short short]

/-- A slice outside the changes stays. -/
theorem slice_changes {qs : List (Word × Nat)} {x : Word} {n : Nat} (keep : Changes qs m heap)
    (gap : Clear qs x n) : slice heap x n = slice m x n :=
  slice_congr fun _ lt => keep.byte gap lt

/-- Chaining words outside the changes stay. -/
theorem chaining_changes {qs : List (Word × Nat)} (keep : Changes qs m heap)
    (gap : Clear qs ctx 32) : chaining heap ctx = chaining m ctx := by
  unfold chaining
  congr 1
  funext i
  rw [keep.read (gap.field (4 * i.val) 4 (by omega))]

/-- Changes outside the context do not matter. -/
theorem Taken.elsewhere {qs : List (Word × Nat)} (h : Taken m heap ctx a)
    (keep : Changes qs heap out) (gap : Clear qs ctx 104) : Taken m out ctx a := by
  have count : readLE out (ctx + 96) 8 = readLE heap (ctx + 96) 8 :=
    keep.read (gap.field 96 8 (by decide))
  refine ⟨?_, count.trans h.count, ?_⟩
  · rw [← h.state]
    refine chaining_changes keep ?_
    simpa [word] using gap.field 0 32 (by decide)
  · rw [← h.buffer, buffered_slice, buffered_slice, waiting, waiting, count]
    refine slice_congr fun i lt => keep.byte (gap.field 32 64 (by decide)) (lt.trans ?_)
    exact Nat.mod_lt _ (by decide)

/-- Two pieces in a row. -/
theorem Taken.trans (h : Taken m heap ctx a) (k : Taken heap out ctx b) :
    Taken m out ctx (a ++ b) := by
  refine ⟨?_, ?_, ?_⟩
  · have full : (complete (bufferedBytes m ctx ++ a)).length % 64 = 0 := by
      rw [complete, List.length_take]
      omega
    rw [k.state, h.state, h.buffer, ← rounds_append _ _ _ full, ← complete_append,
      List.append_assoc]
  · rw [k.count, h.count, List.length_append, BitVec.add_assoc, word, word, word,
      BitVec.ofNat_add]
  · rw [k.buffer, h.buffer, ← pending_append, List.append_assoc]

private theorem waiting_add (count : readLE heap (ctx + 96) 8 = readLE m (ctx + 96) 8 +
    word a.length) : waiting heap ctx = (waiting m ctx + a.length) % 64 := by
  rw [waiting, waiting, count, BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

/-- The number of waiting bytes after a piece. -/
theorem Taken.waits (h : Taken m heap ctx a) :
    waiting heap ctx = (waiting m ctx + a.length) % 64 := waiting_add h.count

/-- A piece that ends at a block boundary. -/
theorem Taken.full (whole : (waiting m ctx + a.length) % 64 = 0)
    (state : chaining heap ctx = rounds (chaining m ctx) (bufferedBytes m ctx ++ a))
    (count : readLE heap (ctx + 96) 8 = readLE m (ctx + 96) 8 + word a.length) :
    Taken m heap ctx a := by
  have full : (bufferedBytes m ctx ++ a).length % 64 = 0 := by
    rw [List.length_append, buffered_slice, slice_length, whole]
  refine ⟨by rw [state, complete_full full], count, ?_⟩
  rw [pending_full full, buffered_slice, waiting_add count, whole]
  rfl

/-- A piece that does not fill the block. -/
theorem Taken.short (small : waiting m ctx + a.length < 64)
    (state : chaining heap ctx = chaining m ctx)
    (count : readLE heap (ctx + 96) 8 = readLE m (ctx + 96) 8 + word a.length)
    (old : slice heap (ctx + 32) (waiting m ctx) = slice m (ctx + 32) (waiting m ctx))
    (new : slice heap (ctx + 32 + word (waiting m ctx)) a.length = a) : Taken m heap ctx a := by
  have less : (bufferedBytes m ctx ++ a).length < 64 := by
    rwa [List.length_append, buffered_slice, slice_length]
  refine ⟨by rw [state, complete_short less, rounds_nil], count, ?_⟩
  rw [pending_short less, buffered_slice, buffered_slice, waiting_add count,
    Nat.mod_eq_of_lt small, slice_add, old, new]

/-- The context represents the longer message. -/
theorem Taken.absorbed (h : Taken m heap ctx a) : Absorbed m heap ctx a := by
  intro bytes prior fits
  have count : readLE heap (ctx + 96) 8 = word (bytes ++ a).length := by
    rw [h.count, prior.count, List.length_append, word, word, word, BitVec.ofNat_add]
  have rest : bufferedBytes heap ctx = pending (bytes ++ a) := by
    rw [h.buffer, prior.pendingBytes, ← pending_append]
  refine ⟨?_, count, by rwa [List.length_append], fun i lt => ?_⟩
  · rw [h.state, prior.state, prior.pendingBytes, rounds_extend]
  · simp only [← rest, buffered_slice] at lt ⊢
    exact (slice_get _ _ lt).symm

end BtcLean.Impl.ISA.Core.Sha
