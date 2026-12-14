import BtcLean.Impl.ISA.Core.ShaChaining
import BtcLean.Impl.ISA.Core.ShaPadding

/-!
  # Core's pending SHA-256 input

  The 104-byte receiver stores the chaining words, up to a block of
  pending data, and the count of bytes written.

  Checked claims:
  * Writes outside the receiver preserve all active SHA state.
  * A byte copy preserves other reads and installs all source bytes.
-/

namespace BtcLean.Impl.ISA.Core.Sha

open BtcLean.Impl.Btcd.RiscV
open Tokenizer (word)
open Scan (Framed)
open BtcLean.Sha256

variable {m heap : Memory} {ctx src len dest base : Word} {bytes : List UInt8} {n : Nat}

/-- Write has processed every complete block of the given message.
The byte count records the full input and only the occupied prefix
of the remaining block is constrained. -/
structure Buffered (m : Memory) (ctx : Word) (bytes : List UInt8) : Prop where
  /-- The receiver stores the chaining state after the complete blocks. -/
  state : chaining m ctx = rounds initialHash (complete bytes)
  /-- The count includes both compressed and pending data. -/
  count : readLE m (ctx + 96) 8 = word bytes.length
  /-- The count is represented without wrapping. -/
  fits : bytes.length < 2 ^ 64
  /-- The buffer holds the original partial block. -/
  buffer : ∀ i (hi : i < (pending bytes).length),
    m (ctx + 32 + word i) = (pending bytes)[i].toBitVec

/-- The buffered state survives writes disjoint from the receiver. -/
theorem Buffered.after (h : Buffered m ctx bytes)
    (frame : Framed m heap base n) (gap : DisjointRead base n ctx 104) :
    Buffered heap ctx bytes := by
  refine ⟨?_, (frame _ _ (gap.field 96 8 (by decide))).trans h.count, h.fits, ?_⟩
  · rw [← h.state]
    unfold chaining
    congr 1
    funext i
    rw [frame _ _ (gap.field (4 * i.val) 4 (by omega))]
  intro i hi
  have fit : 32 + (pending bytes).length ≤ 104 := by rw [pending_length]; omega
  exact (frame.byte (gap.field 32 _ fit) hi).trans (h.buffer i hi)

/-- Install a sequence of bytes in increasing address order. -/
def install (m : Memory) (dest : Word) (bytes : List UInt8) : Memory :=
  fun x => if h : (x - dest).toNat < bytes.length then
    bytes[(x - dest).toNat].toBitVec
  else m x

/-- An installed byte agrees with its source at every valid offset. -/
theorem installed (m : Memory) (dest : Word) (fit : bytes.length < 2 ^ 64)
    (i : Nat) (hi : i < bytes.length) :
    install m dest bytes (dest + word i) = bytes[i].toBitVec := by
  have off : (dest + word i - dest).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  simp only [install, off, dite_eq_left hi]

/-- Installing a byte sequence changes nothing outside its range. -/
theorem installFramed (m : Memory) (dest : Word) (bytes : List UInt8) :
    Framed m (install m dest bytes) dest bytes.length := by
  intro a n clear
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => clear j (by omega))]
    simp only [install, dite_eq_right (Nat.not_lt.mpr (clear n (by omega)))]

end BtcLean.Impl.ISA.Core.Sha
