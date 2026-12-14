import BtcLean.Crypto.Sha256
import BtcLean.Impl.ISA.Initial

/-!
  # The modeled SHA-256 primitive on a byte-addressed memory

  The reply takes its input from the incoming pointer and length.
  Each caller supplies the actual machine arguments, output location
  and permissions. Correctness of the linked SHA implementation is
  separate from this explicit model of its effect.

  Checked claims:
  * The argument reads exactly the given bytes when the slice agrees.
  * Each of the 32 output bytes agrees with Lean's SHA-256 digest.
  * All disjoint reads retain their previous values.
-/

namespace BtcLean.Impl.ISA.ShaReply

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m : Memory} {src len dest : Word} {bytes : List UInt8}

/-- Read the incoming slice in address order before writing the digest. -/
def argument (m : Memory) (src len : Word) : List UInt8 :=
  List.ofFn fun i : Fin len.toNat => UInt8.ofBitVec (m (src + word i.val))

/-- The pointer and length select exactly the represented list of bytes. -/
theorem reads (length : len = word bytes.length) (bound : bytes.length < 2 ^ 64)
    (input : ∀ j (hj : j < bytes.length), m (src + word j) = bytes[j].toBitVec) :
    argument m src len = bytes := by
  apply List.ext_getElem
  · simp only [argument, List.length_ofFn, length, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bound]
  · intro i hi hj
    simp only [argument, List.getElem_ofFn, input i hj]

/-- Return the SHA-256 digest at the primitive's output address. -/
def write (m : Memory) (src len dest : Word) : Memory :=
  let result := Sha256.sha256 (argument m src len)
  fun x => if h : (x - dest).toNat < 32 then
    (result[(x - dest).toNat]'(by simpa [result, Sha256.sha256_length] using h)).toBitVec
  else m x

/-- Every output byte is the corresponding SHA-256 byte of the original slice. -/
theorem digest (length : len = word bytes.length) (bound : bytes.length < 2 ^ 64)
    (input : ∀ j (hj : j < bytes.length), m (src + word j) = bytes[j].toBitVec)
    (j : Nat) (hj : j < (Sha256.sha256 bytes).length) :
    write m src len dest (dest + word j) = (Sha256.sha256 bytes)[j].toBitVec := by
  have fit : j < 32 := hj.trans_le (Sha256.sha256_length bytes).le
  have off : (dest + word j - dest).toNat = j := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  simp only [write, reads length bound input, off, dite_eq_left fit]

/-- The primitive leaves all reads outside its 32-byte output area unchanged. -/
theorem framed (m : Memory) (src len dest : Word) :
    Framed m (write m src len dest) dest 32 := by
  intro a n clear
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => clear j (by omega))]
    simp only [write, dite_eq_right (Nat.not_lt.mpr (clear n (by omega)))]

end BtcLean.Impl.ISA.ShaReply
