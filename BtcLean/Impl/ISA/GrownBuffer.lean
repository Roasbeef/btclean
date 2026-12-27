import BtcLean.Impl.ISA.HeldBuffer
import BtcLean.Impl.ISA.LegacyBuffer
import BtcLean.Impl.ISA.RV64.DeletionRunning
import BtcLean.Impl.ISA.X86.GoNew
import BtcLean.Impl.ISA.X86.WireNumber

/-!
  # A Go buffer whose slice grew

  The method grow of bytes.Buffer replaces the slice of a buffer by a larger one.
  Then the methods Write and WriteByte store the new bytes. No byte of the buffer
  was read. These facts hold on x86-64 and on RV64.

  Checked claims:
  * The fields and the bytes of a buffer give its message.
  * A stored byte extends the message by the low byte of the stored word.
-/

namespace BtcLean.Impl.ISA.BufferGrow

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields Holds)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86 (New)

/-- The fields of a buffer without read bytes. -/
def header (ptr : Word) (len room : Nat) : Fields :=
  [(0, 8, ptr), (8, 8, word len), (16, 8, word room), (24, 8, 0)]

/-- What the method grow leaves behind: the buffer has a new slice of `new`
bytes, and its length already covers the next `n` bytes. -/
def Grown (p : Permissions) (H : GoHeap) (o : Word) (msg : List UInt8) (n : Nat) (m heap : Memory) :
    Prop :=
  ∃ (ptr : Word) (new : Nat), New p H ptr new m heap ∧
    Holds heap o (header ptr (msg.length + n) new) ∧ msg.length + n ≤ new ∧ new < 2 ^ 62 ∧
    Stored ptr msg heap

variable {p : Permissions} {H : GoHeap} {a : StackArea} {o ptr cap v : Word} {room : Nat}
  {I : Word → Prop} {m : Memory} {msg : List UInt8}

/-- The bytes that a call would read are stored there. -/
theorem stored_of {b : Word} (small : msg.length < 2 ^ 64)
    (same : ShaReply.argument m b (word msg.length) = msg) : Stored b msg m := by
  intro i hi
  have width : (word msg.length).toNat = msg.length := Nat.mod_eq_of_lt small
  have at_ : (ShaReply.argument m b (word msg.length))[i]'(by rw [same]; exact hi) = msg[i] := by
    simp only [same]
  rw [← at_]
  simp [ShaReply.argument]

/-- The bytes of the message are stored at the start of the slice. -/
theorem stored (h : HeldBuffer p H a I o ptr cap msg m) : Stored ptr msg m :=
  stored_of (by have := h.holds.fits; have := h.holds.small; omega) h.holds.bytes

/-- The buffer holds its fields. -/
theorem fields (h : HeldBuffer p H a I o ptr cap msg m) :
    Holds m o (header ptr msg.length cap.toNat) := by
  have same : word cap.toNat = cap := by simp [word]
  simpa [header, Holds, word, same] using
    And.intro h.holds.base ⟨h.holds.size, h.holds.room, h.holds.unread⟩

/-- The fields lie in the buffer. -/
theorem header_inside {len : Nat} : ∀ q ∈ header ptr len room, q.1 + q.2.1 ≤ 40 := by
  simp [header]

/-- The fields and the bytes of a buffer. -/
theorem header_at (fields : Holds m o (header ptr msg.length room)) (bytes : Stored ptr msg m)
    (fits : msg.length ≤ room) (small : room < 2 ^ 62) : BufferAt m o ptr (word room) msg := by
  have width : (word room).toNat = room := Nat.mod_eq_of_lt (by omega)
  have first := fields (0, 8, ptr) (.head _)
  exact {
    base := by simpa [word] using first
    size := fields (8, 8, word msg.length) (by simp [header])
    room := fields (16, 8, word room) (by simp [header])
    unread := fields (24, 8, 0) (by simp [header])
    fits := by rwa [width]
    small := by rwa [width]
    bytes := X86.Wire.stored_argument bytes (by omega) }

/-- The low byte of a word, as an element of the message. -/
abbrev low (v : Word) : UInt8 := UInt8.ofBitVec (v.truncate 8)

/-- The stored byte follows the old ones. -/
theorem append_byte (bytes : Stored ptr msg m) (small : msg.length + 1 < 2 ^ 64) :
    Stored ptr (msg ++ [low v]) (storeLE 1 m (ptr + word msg.length) v) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  have far : (ptr + word i - (ptr + word msg.length)).toNat = (word i - word msg.length).toNat :=
    congrArg BitVec.toNat (by ring)
  have left : (word i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have right : (word msg.length).toNat = msg.length := Nat.mod_eq_of_lt (by omega)
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
  · rw [List.getElem_append_left lt, ← bytes i lt, storeLE, ite_eq_right]
    rw [far, BitVec.toNat_sub, left, right]
    omega
  simp [storeLE, low]

end BtcLean.Impl.ISA.BufferGrow
