import BtcLean.Impl.ISA.Core.ShaDigest
import BtcLean.Impl.ISA.Core.ShortHashState

/-!
  # Core's SHA-1 and RIPEMD-160 in pieces

  Write first fills a started block, then compresses the full blocks of the
  input and keeps the rest in the buffer. Finalize writes the padding and the
  length in the same way. Each piece takes in some bytes. The description only
  uses the memory of the receiver.

  Checked claims:
  * Two pieces in a row take in both inputs.
  * A piece that ends at a block boundary leaves an empty buffer.
  * A piece that does not fill the block only extends the buffer.
  * `Holds.taken`: a receiver of a message holds the longer message after the
    piece.
  * `Taken.digest`: after the padding, the chaining words are the digest.
-/

namespace BtcLean.Impl.ISA.Core.ShortHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (complete pending pending_length slice slice_length slice_get
  slice_add slice_congr complete_full pending_full complete_short pending_short complete_append
  pending_append)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {h : ShortHash} {m heap out : Memory} {ctx : Word} {a b msg : List UInt8}

/-- The five chaining words of a receiver. -/
def chaining (m : Memory) (ctx : Word) : Array UInt32 :=
  Array.ofFn fun i : Fin 5 => UInt32.ofBitVec ((readLE m (ctx + word (4 * i.val)) 4).truncate 32)

/-- The number of bytes that wait in the buffer. -/
def waiting (m : Memory) (ctx : Word) : Nat := (readLE m (ctx + 88#64) 8).toNat % 64

/-- The bytes that wait in the buffer. -/
def buffered (m : Memory) (ctx : Word) : List UInt8 := slice m (ctx + 20#64) (waiting m ctx)

/-- The receiver in `heap` is the one in `m` after it took in the input. -/
structure Taken (h : ShortHash) (m heap : Memory) (ctx : Word) (input : List UInt8) : Prop where
  /-- The full blocks are compressed. -/
  state : chaining heap ctx = h.rounds (chaining m ctx) (complete (buffered m ctx ++ input))
  /-- The bytes are counted. -/
  count : readLE heap (ctx + 88#64) 8 = readLE m (ctx + 88#64) 8 + word input.length
  /-- The rest is in the buffer. -/
  buffer : buffered heap ctx = pending (buffered m ctx ++ input)

/-- A chaining word. -/
theorem chaining_get (m : Memory) (ctx : Word) {i : Nat} (lt : i < 5) :
    (chaining m ctx)[i]! = UInt32.ofBitVec ((readLE m (ctx + word (4 * i)) 4).setWidth 32) := by
  rw [getElem!_pos _ _ (by simpa [chaining] using lt)]
  simp [chaining]

private theorem rounds_nil (s : Array UInt32) : h.rounds s [] = s := rfl

private theorem buffered_length (m : Memory) (ctx : Word) :
    (buffered m ctx).length = waiting m ctx := slice_length _ _ _

private theorem waiting_lt (m : Memory) (ctx : Word) : waiting m ctx < 64 :=
  Nat.mod_lt _ (by decide)

/-- An untouched receiver took in nothing. -/
theorem Taken.none (h : ShortHash) (m : Memory) (ctx : Word) : Taken h m m ctx [] := by
  have short : (buffered m ctx).length < 64 := buffered_length m ctx ▸ waiting_lt m ctx
  refine ⟨?_, (BitVec.add_zero _).symm, ?_⟩
  · rw [List.append_nil, complete_short short, rounds_nil]
  · rw [List.append_nil, pending_short short]

/-- Chaining words outside the changes stay. -/
theorem chaining_changes {qs : List (Word × Nat)} (keep : Changes qs m heap)
    (gap : Clear qs ctx 20) : chaining heap ctx = chaining m ctx := by
  unfold chaining
  congr 1
  funext i
  rw [keep.read (gap.field (4 * i.val) 4 (by omega))]

/-- Changes outside the receiver do not matter. -/
theorem Taken.elsewhere {qs : List (Word × Nat)} (t : Taken h m heap ctx a)
    (keep : Changes qs heap out) (gap : Clear qs ctx 96) : Taken h m out ctx a := by
  have count : readLE out (ctx + 88#64) 8 = readLE heap (ctx + 88#64) 8 :=
    keep.read (gap.field 88 8 (by decide))
  refine ⟨?_, count.trans t.count, ?_⟩
  · rw [← t.state]
    refine chaining_changes keep ?_
    simpa [word] using gap.field 0 20 (by decide)
  · rw [← t.buffer, buffered, buffered, waiting, waiting, count]
    exact slice_congr fun i lt => keep.byte (gap.field 20 64 (by decide))
      (lt.trans (waiting_lt heap ctx))

/-- Two pieces in a row. -/
theorem Taken.trans (t : Taken h m heap ctx a) (k : Taken h heap out ctx b) :
    Taken h m out ctx (a ++ b) := by
  refine ⟨?_, ?_, ?_⟩
  · have full : (complete (buffered m ctx ++ a)).length % 64 = 0 := by
      rw [complete, List.length_take]
      omega
    rw [k.state, t.state, t.buffer, ← rounds_append _ _ _ _ full, ← complete_append,
      List.append_assoc]
  · rw [k.count, t.count, List.length_append, BitVec.add_assoc, word, word, word,
      BitVec.ofNat_add]
  · rw [k.buffer, t.buffer, ← pending_append, List.append_assoc]

private theorem waiting_add (count : readLE heap (ctx + 88#64) 8 = readLE m (ctx + 88#64) 8 +
    word a.length) : waiting heap ctx = (waiting m ctx + a.length) % 64 := by
  rw [waiting, waiting, count, BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

/-- The number of waiting bytes after a piece. -/
theorem Taken.waits (t : Taken h m heap ctx a) :
    waiting heap ctx = (waiting m ctx + a.length) % 64 := waiting_add t.count

/-- A piece that ends at a block boundary. -/
theorem Taken.full (whole : (waiting m ctx + a.length) % 64 = 0)
    (state : chaining heap ctx = h.rounds (chaining m ctx) (buffered m ctx ++ a))
    (count : readLE heap (ctx + 88#64) 8 = readLE m (ctx + 88#64) 8 + word a.length) :
    Taken h m heap ctx a := by
  have full : (buffered m ctx ++ a).length % 64 = 0 := by
    rw [List.length_append, buffered_length, whole]
  refine ⟨by rw [state, complete_full full], count, ?_⟩
  rw [pending_full full, buffered, waiting_add count, whole]
  rfl

/-- A piece that does not fill the block. -/
theorem Taken.short (small : waiting m ctx + a.length < 64)
    (state : chaining heap ctx = chaining m ctx)
    (count : readLE heap (ctx + 88#64) 8 = readLE m (ctx + 88#64) 8 + word a.length)
    (old : slice heap (ctx + 20#64) (waiting m ctx) = slice m (ctx + 20#64) (waiting m ctx))
    (new : slice heap (ctx + 20#64 + word (waiting m ctx)) a.length = a) :
    Taken h m heap ctx a := by
  have less : (buffered m ctx ++ a).length < 64 := by
    rwa [List.length_append, buffered_length]
  refine ⟨by rw [state, complete_short less, rounds_nil], count, ?_⟩
  rw [pending_short less, buffered, buffered, waiting_add count, Nat.mod_eq_of_lt small,
    slice_add, old, new]

private theorem initial_size (h : ShortHash) : h.initial.size = 5 := by cases h <;> rfl

/-- The chaining words of a message. -/
theorem Holds.words (held : Holds h m ctx msg) :
    chaining m ctx = h.rounds h.initial (complete msg) := by
  have size := rounds_size h (initial_size h) (complete msg)
  refine Array.ext (by simp [chaining, size]) fun i lt lt' => ?_
  have five := lt'.trans_eq size
  have := held.state i five
  rw [getElem!_pos (h.rounds h.initial (complete msg)) i lt'] at this
  simpa [chaining] using this

/-- The buffer has the remainder of the message. -/
theorem Holds.rest (held : Holds h m ctx msg) : buffered m ctx = pending msg := by
  have size : waiting m ctx = (pending msg).length := by
    rw [waiting, held.count, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt held.fits, pending_length]
  refine List.ext_getElem (by rw [buffered_length, size]) fun i lt lt' => ?_
  exact UInt8.toBitVec_inj.mp ((slice_get _ _ lt).trans (held.buffer i lt'))

/-- Chaining words, a count and a buffer for a message. -/
theorem holds_of (state : chaining m ctx = h.rounds h.initial (complete msg))
    (count : readLE m (ctx + 88#64) 8 = word msg.length) (fits : msg.length < 2 ^ 64)
    (rest : buffered m ctx = pending msg) : Holds h m ctx msg := by
  refine ⟨fun i lt => ?_, count, fits, fun i lt => ?_⟩
  · rw [← state, chaining_get _ _ lt]
  · simp only [← rest, buffered] at lt ⊢
    exact (slice_get _ _ lt).symm

/-- The initial words and a zero count belong to the empty message. -/
theorem holds_initial (words : ∀ i < 5, (readLE m (ctx + word (4 * i)) 4).truncate 32 =
    h.initial[i]!.toBitVec) (count : readLE m (ctx + 88#64) 8 = 0) : Holds h m ctx [] :=
  ⟨fun i lt => congrArg UInt32.ofBitVec (words i lt), count, by decide,
    fun _ lt => absurd lt (Nat.not_lt_zero _)⟩

/-- The receiver holds the longer message. -/
theorem Holds.taken (held : Holds h m ctx msg) (t : Taken h m heap ctx a)
    (fits : msg.length + a.length < 2 ^ 64) : Holds h heap ctx (msg ++ a) := by
  refine holds_of ?_ ?_ (by rwa [List.length_append]) ?_
  · have full : (complete msg).length % 64 = 0 := by
      rw [complete, List.length_take]
      omega
    rw [t.state, held.words, held.rest, complete_append msg a, rounds_append _ _ _ _ full]
  · rw [t.count, held.count, List.length_append, word, word, word, BitVec.ofNat_add]
  · rw [t.buffer, held.rest, ← pending_append]

/-- The padding ends at a block boundary. -/
theorem padding_length (h : ShortHash) (n : Nat) : (n + (h.padding n).length) % 64 = 0 := by
  cases h
  · simp only [padding, Sha256.word64Bytes, List.length_append, List.length_cons,
      List.length_replicate, List.length_reverse, List.length_nil]
    omega
  · exact Sha.padding_length n

/-- After the padding, the chaining words are the digest of the message. -/
theorem Taken.digest (t : Taken h m heap ctx (h.padding (readLE m (ctx + 88#64) 8).toNat))
    (held : Holds h m ctx msg) : h.unpack (chaining heap ctx) = h.digest msg := by
  have count : (readLE m (ctx + 88#64) 8).toNat = msg.length := by
    rw [held.count, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt held.fits]
  have full : (pending msg ++ h.padding msg.length).length % 64 = 0 := by
    have := h.padding_length msg.length
    rw [List.length_append, pending_length]
    omega
  rw [t.state, count, held.words, held.rest, complete_full full, resume]

/-- The eight bytes of the length at the end of the padding. -/
def lengthBytes : ShortHash → UInt64 → List UInt8
  | .ripemd160, bits => (Sha256.word64Bytes bits).reverse
  | .sha1, bits => Sha256.word64Bytes bits

/-- The padding of a message with `c` bytes: a part of a table and the length. -/
theorem padding_parts (h : ShortHash) (c : Word) : h.padding c.toNat =
    ((0x80 : UInt8) :: List.replicate 63 0).take ((119#64 - c).toNat % 64 + 1) ++
      h.lengthBytes (UInt64.ofBitVec (c <<< 3)) := by
  have parts := Sha.padding_parts c
  cases h with
  | sha1 => exact parts
  | ripemd160 =>
    have bits : UInt64.ofNat (c.toNat * 8) = UInt64.ofBitVec (c <<< 3) := by
      apply UInt64.toBitVec_inj.mp
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [Sha.padding, bits] at parts
    rw [padding, bits]
    exact congrArg (· ++ _) (List.append_cancel_right parts)

end BtcLean.Impl.ISA.Core.ShortHash
