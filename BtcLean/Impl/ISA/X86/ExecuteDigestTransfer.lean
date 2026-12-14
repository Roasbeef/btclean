import BtcLean.Impl.ISA.X86.ExecuteRipemdFrame

/-!
  # Overlapping x86-64 vector transfers of a RIPEMD-160 result

  Checked claims:
  * Four eight-byte stores touch exactly the twenty output bytes.
  * The later vector overwrites the twelve common bytes with the
    same source data.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

/-- Two overlapping stores move all twenty bytes. Both vector
loads read from the initial memory when the source is disjoint. -/
def digestTransfer (m : Memory) (src dst : Word) : Memory :=
  let a := storeLE 8 m (dst + 0#64) (readLE m src 8)
  let b := storeLE 8 a (dst + 8) (readLE m (src + 8) 8)
  let c := storeLE 8 b (dst + 4) (readLE m (src + 4) 8)
  storeLE 8 c (dst + 12) (readLE m (src + 12) 8)

/-- Every read disjoint from the twenty output bytes is unchanged. -/
theorem digestTransfer_framed (m : Memory) (src dst : Word) :
    Framed m (digestTransfer m src dst) dst 20 := by
  unfold digestTransfer
  iterate 4 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

private theorem storeByte (m before : Memory) (src dst : Word) (j : Nat) (inWord : j < 8) :
    storeLE 8 before dst (readLE m src 8) (dst + word j) = m (src + word j) := by
  have repr : (word j).toNat = j := Nat.mod_eq_of_lt (by omega)
  rw [storeLE, BitVec.add_comm dst, BitVec.add_sub_cancel]
  simp only [repr, ite_eq_left inWord]
  exact byteOfWord m src ⟨j, inWord⟩

private theorem skipByte (before : Memory) (dst val : Word) {pos : Word} {k j : Nat}
    (bound : ∀ i : Fin k, 8 ≤ ((0 : Word) + word i.val - pos).toNat) (inWord : j < k) :
    storeLE 8 before (dst + pos) val (dst + word j) = before (dst + word j) := by
  have gap : DisjointRead (dst + pos) 8 (dst + 0#64) k := DisjointRead.atOffsets dst bound
  rw [BitVec.add_zero] at gap
  exact ite_eq_right (Nat.not_lt.mpr (gap j inWord))

/-- The first four result bytes come from the leading store.
The second vector supplies the remaining sixteen bytes. -/
theorem digestTransfer_byte (m : Memory) (src dst : Word) (j : Nat) (hj : j < 20) :
    digestTransfer m src dst (dst + word j) = m (src + word j) := by
  unfold digestTransfer
  by_cases last : 12 ≤ j
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le last
    rw [show word (12+k) = 12 + word k from BitVec.ofNat_add _ _,
      ← BitVec.add_assoc, ← BitVec.add_assoc]
    exact storeByte _ _ _ _ _ (by omega)
  rw [skipByte _ _ _ (by decide) (show j < 12 by omega)]
  by_cases mid : 4 ≤ j
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le mid
    rw [show word (4+k) = 4 + word k from BitVec.ofNat_add _ _,
      ← BitVec.add_assoc, ← BitVec.add_assoc]
    exact storeByte _ _ _ _ _ (by omega)
  rw [skipByte _ _ _ (by decide) (show j < 4 by omega),
    skipByte _ _ _ (by decide) (show j < 4 by omega), BitVec.add_zero]
  exact storeByte _ _ _ _ _ (by omega)

end BtcLean.Impl.ISA.X86.Execute
