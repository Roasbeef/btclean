import BtcLean.Impl.ISA.HeapScript
import BtcLean.Impl.ISA.PieceCopy

/-!
  # Moving a script object

  A routine builds a new script in a local object and then moves the 32
  bytes of that object into its caller's. A block keeps its address, but
  inline bytes move along with the object.

  Checked claims:
  * The target object holds the same script and owns the same block.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m heap : Memory} {dst src data : Word} {cap n o w : Nat} {bytes : List UInt8}

/-- Where the bytes are after the object has moved to `dst`. -/
def movedData (dst data : Word) (cap : Nat) : Word := if cap = 0 then dst else data

/-- Moving the object moves the script's block along. -/
theorem scriptBlocks_moved (dst data : Word) (cap : Nat) :
    scriptBlocks (movedData dst data cap) cap = scriptBlocks data cap := by
  unfold scriptBlocks movedData
  split <;> rfl

/-- A complete copy of a range preserves the words in it. -/
theorem PieceCopy.read (h : PieceCopy m heap dst src n fun _ => True) (fit : o + w ≤ n) :
    readLE heap (dst + BitVec.ofNat 64 o) w = readLE m (src + BitVec.ofNat 64 o) w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have := h.bytes (o + w) (by omega) trivial
    simp only [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    rw [readLE, readLE, ih (by omega), this]

/-- So does a part at the start keep its bytes. -/
theorem PieceCopy.slice (h : PieceCopy m heap dst src n fun _ => True) (le : o ≤ n)
    (short : n < 2 ^ 64) :
    ShaReply.argument heap dst (word o) = ShaReply.argument m src (word o) := by
  unfold ShaReply.argument
  congr 1
  funext j
  have lt := j.isLt
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)] at lt
  rw [h.bytes j.val (by omega) trivial]

/-- The moved object holds the same script. -/
theorem HeapScript.moved (h : HeapScript m src data cap bytes)
    (copy : PieceCopy m heap dst src 32 fun _ => True)
    (gap : 28 < cap → DisjointRead dst 32 data bytes.length) :
    HeapScript heap dst (movedData dst data cap) cap bytes := by
  have size := copy.read (o := 28) (w := 4) (by decide)
  rcases h.form with ⟨short, rfl, rfl, field⟩ | ⟨some, block⟩
  · refine ⟨.inl ⟨short, by simp [movedData], rfl, size.trans field⟩, Eq.trans ?_ h.bytes⟩
    exact copy.slice (by omega) (by decide)
  · have data_ : movedData dst data cap = data := ite_eq_right (by omega)
    rw [data_]
    refine ⟨.inr ⟨some, size.trans block.size, ?_, ?_, block.fits, block.small⟩, ?_⟩
    · have := copy.read (o := 0) (w := 8) (by decide)
      simpa using this.trans (by simpa using block.ptr)
    · exact (copy.read (o := 8) (w := 4) (by decide)).trans block.room
    · refine (copy.changes.argument (.single ?_)).trans h.bytes
      have := gap some
      rwa [show (word bytes.length).toNat = bytes.length by
        have := h.short
        rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]

end BtcLean.Impl.ISA
