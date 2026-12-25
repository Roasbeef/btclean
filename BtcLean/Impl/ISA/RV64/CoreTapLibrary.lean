import BtcLean.Impl.ISA.LibraryJoin
import BtcLean.Impl.ISA.RV64.CompareLibrary
import BtcLean.Impl.ISA.RV64.CoreShaLibrary
import BtcLean.Impl.ISA.RV64.XOnlyLibrary

/-!
  # One library for Core's Taproot functions on RV64

  The Taproot functions call the hash services, memcmp and libsecp256k1. No
  two of these have the same entry.

  Checked claims:
  * One library covers the three contracts, so their conditions can be met
    together.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTap

open BtcLean.Impl.Btcd.RiscV (State)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {encode : Point → Vector UInt8 64} {s : State}

/-- The three contracts as one library. -/
def tapLibrary (p : Permissions) (encode : Point → Vector UInt8 64) : Library :=
  ((CoreSha.library p).join (Compare.library p)).join (XOnly.library p encode)

private theorem sha_compare (one : (CoreSha.library p).ready s) :
    ¬(Compare.library p).ready s := by
  obtain ⟨j, entry, -⟩ := one
  intro other
  have same := entry.pc.symm.trans other.pc
  revert same
  cases j <;> decide

private theorem sha_secp (one : (CoreSha.library p).ready s) :
    ¬(XOnly.library p encode).ready s := by
  obtain ⟨j, entry, -⟩ := one
  rintro ⟨k, other, -⟩
  have same := entry.pc.symm.trans other.pc
  revert same
  cases j <;> cases k <;> decide

private theorem compare_secp (one : (Compare.library p).ready s) :
    ¬(XOnly.library p encode).ready s := by
  rintro ⟨k, other, -⟩
  have same := one.pc.symm.trans other.pc
  revert same
  cases k <;> decide

/-- The joined library covers all three contracts. -/
theorem tapLibrary_covers :
    (tapLibrary p encode).Covers (CoreSha.library p) ∧
      (tapLibrary p encode).Covers (Compare.library p) ∧
      (tapLibrary p encode).Covers (XOnly.library p encode) :=
  ⟨Library.join_left (Library.join_left (.refl fun _ => CoreSha.library_replies)
      fun _ => sha_compare) fun _ => sha_secp,
    Library.join_left (Library.join_right (.refl fun _ => Compare.library_replies)
      fun _ one two => sha_compare two one) fun _ => compare_secp,
    Library.join_right (.refl fun _ => XOnly.library_replies) fun _ one two =>
      two.elim (fun sha => sha_secp sha one) fun order => compare_secp order one⟩

end BtcLean.Impl.ISA.RV64.CoreTap
