import BtcLean.Impl.ISA.Core.LegacyScripts
import BtcLean.Impl.ISA.Core.Storage

/-!
  # Byte layout of both Core transaction vectors

  Each CTxIn uses 104 bytes and each CTxOut uses 40. Each
  script occupies a 32-byte object with a pointer, capacity and
  biased size. Base signature hashing reads no witness fields.

  Checked claims:
  * An in-bounds record selects the corresponding input or output.
  * The pointer, capacity and size recover the external script object.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

/-- A record vector concatenates the byte images of its entries. -/
def array {α : Type} (base : Word) (width : Nat) (xs : List α)
    (bytes : Nat → α → Nat → BitVec 8) : Segment :=
  ⟨base, width * xs.length, fun j =>
    if hi : j / width < xs.length then
      bytes (j / width) xs[j / width] (j % width)
    else 0⟩

/-- The address of the record at the given zero-based index. -/
def entry (base : Word) (width i : Nat) : Word := base + word (width * i)

/-- All bytes of the selected record come from the selected element. -/
theorem Installed.entryAt {α : Type} {base : Word} {width i : Nat} {xs : List α}
    {bytes : Nat → α → Nat → BitVec 8} {m : Memory} {ls : List Segment} (h : Installed m ls)
    (mem : array base width xs bytes ∈ ls) (hi : i < xs.length) (k : Nat) (hk : k < width) :
    m (entry base width i + word k) = bytes i xs[i] k := by
  have fit := Nat.mul_le_mul_left width hi
  rw [Nat.mul_succ] at fit
  have div : (width * i + k) / width = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add]
  have rem : (width * i + k) % width = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  rw [entry, BitVec.add_assoc, ← BitVec.ofNat_add]
  have placed := h _ mem (width * i + k) (by change _ < width * xs.length; omega)
  simpa only [array, div, rem, dite_eq_left hi] using placed

/-- Byte at a given offset within a little-endian field. -/
def octet (v : Word) (j : Nat) : BitVec 8 := (v >>> (8 * j)).truncate 8

/-- The capacity at offset eight gives the aligned reservation. The size
at offset 28 adds the external storage bias of 29. -/
def objectByte (ptr : Word) (n j : Nat) : BitVec 8 :=
  if j < 8 then octet ptr j
  else if j < 12 then octet (word (reserve n)) (j - 8)
  else if 28 ≤ j then octet (word (n + 29)) (j - 28)
  else 0

/-- The external prevector describes exactly the script length and
allocation used to construct it. -/
theorem objectAt {ptr p : Word} {n : Nat} {m : Memory} (bound : n < 2 ^ 31)
    (bytes : ∀ j, j < 32 → m (p + word j) = objectByte ptr n j) :
    Storage m p ptr n ∧ readLE m (p + 8) 4 = word (reserve n) := by
  have small : n + 29 < 2 ^ 32 := by omega
  have cap := reserve_spec n
  refine ⟨Or.inr ⟨Field.readNat ?_ small, Field.read8 ?_⟩, Field.readNat ?_ (by omega)⟩
  · intro j hj
    rw [show (28 : Word) = word 28 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
      bytes _ (by omega)]
    rw [objectByte, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
    rfl
  · intro j hj
    rw [bytes _ (by omega)]
    simp [objectByte, octet, hj]
  · intro j hj
    rw [show (8 : Word) = word 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
      bytes _ (by omega)]
    simp [objectByte, octet, show 8 + j < 12 by omega]

/-- The legacy input stores the outpoint, external script and sequence.
The final 24 bytes hold an empty witness vector. -/
def inputByte (ptr : Word) (x : TxIn) (j : Nat) : BitVec 8 :=
  if hj : j < 32 then
    (x.prevout.txid.val[j]'(by rw [x.prevout.txid.property]; exact hj)).toBitVec
  else if j < 36 then octet (x.prevout.vout.toBitVec.zeroExtend 64) (j - 32)
  else if j < 40 then 0
  else if j < 72 then objectByte ptr x.scriptSig.code.val.length (j - 40)
  else if j < 76 then octet (x.sequence.toBitVec.zeroExtend 64) (j - 72)
  else 0

/-- The amount precedes the external script object in each output. -/
def outputByte (ptr : Word) (x : TxOut) (j : Nat) : BitVec 8 :=
  if j < 8 then octet x.value.toBitVec j
  else objectByte ptr x.scriptPubKey.code.val.length (j - 8)

end BtcLean.Impl.ISA.Core.Legacy
