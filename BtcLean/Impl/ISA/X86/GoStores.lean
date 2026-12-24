import BtcLean.Impl.ISA.X86.GoCopies

/-!
  # Stores that extend a Go buffer on x86-64

  Go code writes headers and integers to a buffer with plain stores of one,
  two, four or eight bytes in little-endian order.

  Checked claims:
  * After the store the buffer holds its old contents and then the bytes of
    the stored word.
  * The routine keeps its frame, its code and its inputs.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g buf a v base pc fs : Word}
  {depth cost size k : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields}
  {out chunk : List UInt8} {code : Array (BitVec 8)} {r : Nat → Word} {f : Flags}
  {post : State → Prop}

/-- The bytes of a number in little-endian order. -/
theorem word_byte (n : Nat) {i : Nat} (small : i < 8) :
    (word n >>> (8 * i)).truncate 8 = (UInt8.ofNat (n / 256 ^ i)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  change _ = (BitVec.ofNat 8 (n / 256 ^ i)).toNat
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, word,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  interval_cases i <;> norm_num <;> omega

/-- A little-endian store after the contents of a buffer. -/
theorem stored_append (h : Stored buf out m) (width : chunk.length = k)
    (bytes : ∀ i (hi : i < chunk.length), (v >>> (8 * i)).truncate 8 = chunk[i].toBitVec)
    (small : out.length + k < 2 ^ 64) :
    Stored buf (out ++ chunk) (storeLE k m (buf + word out.length) v) := by
  intro i hi
  rw [List.length_append] at hi
  have off : (buf + word i - (buf + word out.length)).toNat =
      if i < out.length then 2 ^ 64 + i - out.length else i - out.length := by
    simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    split_ifs <;> omega
  unfold storeLE
  dsimp only
  rw [off]
  by_cases low : i < out.length
  · rw [ite_eq_left low, ite_eq_right (by omega), h i low, List.getElem_append_left low]
  rw [ite_eq_right low, ite_eq_left (by omega), bytes _ (by omega),
    List.getElem_append_right (by omega)]

/-- A routine extends a buffer that it owns with one store. -/
theorem Kept.extend (user : Canonical p) (h : Kept p H L sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (own : GoOwned p H ⟨sp, depth, L.top⟩ I buf size m)
    (free : ∀ i, i < size → ¬H.live first (buf + word i)) (stored : Stored buf out m)
    (chunk : List UInt8) (width : chunk.length = k) (at_ : a = buf + word out.length)
    (bytes : ∀ i (hi : i < chunk.length), (v >>> (8 * i)).truncate 8 = chunk[i].toBitVec)
    (room : out.length + k ≤ size) (narrow : size < 2 ^ 63)
    (run : ∀ q, Kept p H L sp g depth I start first l cost q → Mapped base code q →
      GoOwned p H ⟨sp, depth, L.top⟩ I buf size q → Stored buf (out ++ chunk) q →
      CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable a k ∧ CheckedArrives p ⟨pc, r, f, storeLE k m a v, fs⟩ post := by
  subst at_
  have writes : Changes [(buf, size)] m (storeLE k m (buf + word out.length) v) :=
    .store (List.mem_singleton_self _) room rfl _ _
  have next := h.object own free writes
  exact ⟨user.write (own.write.field _ _ room), run _ next (text.now next.frame)
    (own.after (own.own (C := writerAssert) (rs := [(buf, size)]) (List.mem_singleton_self _)
      writes).grown) (stored_append stored width bytes (by omega))⟩

end BtcLean.Impl.ISA.X86
