import BtcLean.Impl.ISA.SerializerCompact
import BtcLean.Impl.ISA.RV64.ExecuteCompactReturn

/-!
  # RV64 CompactSize agreement for bounded inputs

  Checked claims:
  * The actual byte stores encode each selected input count.
  * The width is at most three, including the FD case.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- Every bounded count fits the caller's eight-byte scratch slice. -/
theorem compactLength_bound (value : Word) :
    0 < (compactLength value).toNat ∧ (compactLength value).toNat ≤ 3 := by
  unfold compactLength
  split <;> decide

/-- Reading the actual slice gives the independent CompactSize encoding
for any count representable by the byte or FD arm. -/
theorem compactArgument (m : Memory) (base : Word) {n : Nat} (bound : n < 2 ^ 16) :
    ShaReply.argument (compactBytes m base (word n)) base (compactLength (word n)) =
      CompactSize.encode (UInt64.ofNat n) := by
  have size : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  rw [compactBytes, compactLength, size]
  split
  · rename_i small
    apply SerializerCompact.short small
    simp [storeLE]
  rename_i long
  obtain ⟨marker, payload⟩ := compactFD_read m base (word n)
  exact SerializerCompact.medium (by omega) bound marker payload

/-- The serializer appends at most three bytes for one bounded count. -/
theorem compactArgument_length {n : Nat} (bound : n < 2 ^ 16) :
    (CompactSize.encode (UInt64.ofNat n)).length ≤ 3 := by
  rw [← compactArgument (fun _ => 0) 0 bound, ShaReply.argument, List.length_ofFn]
  exact (compactLength_bound _).2

end BtcLean.Impl.ISA.RV64.Execute
