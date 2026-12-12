import BtcLean.Impl.ISA.X86.Decode
import BtcLean.Impl.Btcd.RiscV.Text

/-!
  # Fetching a variable-length instruction from byte memory

  Only the bytes of the consumed instruction must be fetched. In particular a
  one-byte return can end on the last executable byte of a page.

  Checked claims:
  * At any load address, the mapped bytes consumed by a successful decode
    independently decode to the same operation.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Memory Word)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

/-- The exact byte interval fetched for an instruction of length n. -/
def parcels (m : Memory) (pc : Word) (n : Nat) : List (BitVec 8) :=
  List.ofFn fun i : Fin n => m (pc + BitVec.ofNat 64 i.val)

/-- The fetched instruction bytes agree with the symbol at any load address. -/
theorem parcels_eq_slice {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (hm : Mapped base code m) {off n : Nat} (bound : off + n ≤ code.size) :
    parcels m (base + BitVec.ofNat 64 off) n = (code.toList.drop off).take n := by
  apply List.ext_getElem
  · simp [parcels]
    omega
  · intro i hi _
    have lt : off + i < code.size := by simp [parcels] at hi; omega
    simp only [parcels, List.getElem_ofFn, List.getElem_take, List.getElem_drop,
      BitVec.add_assoc, ← BitVec.ofNat_add, hm (off + i) lt]
    simp [lt]

/-- Deterministic memory fetch stops at the exact decoded length, even if
there are arbitrary bytes beyond the end of the instruction. -/
theorem fetch_of_decodeAt {base : Word} {code : Array (BitVec 8)} {m : Memory}
    {off n : Nat} {op : Instruction} (hm : Mapped base code m)
    (dec : decodeAt code off = some (op, n)) :
    firstDecode (parcels m (base + BitVec.ofNat 64 off)) 15 = some (op, n) := by
  obtain ⟨_, width, bound, eq⟩ := decodeAt_first dec
  apply firstDecode_stable _ width
  exact (firstDecode_congr (fun i hi => parcels_eq_slice hm
    (show off + i ≤ code.size by omega))).trans eq

end BtcLean.Impl.ISA.X86
