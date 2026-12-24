import BtcLean.Impl.ISA.RV64.WitnessHashFrame
import BtcLean.Impl.ISA.Core.Bip143.Operands
import BtcLean.Impl.ISA.Core.Bip143.OutputRow
import BtcLean.Impl.ISA.Core.Bip143.Cached
import BtcLean.Impl.ISA.Core.Bip143.Blank

/-!
  # The caller's objects in an RV64 SignatureHash call

  The object layout is shared with x86-64. Here every caller range lies
  outside the RV64 stack block. The machine model requires natural
  alignment, so the four objects start at multiples of eight.

  Checked claims:
  * Every field of an aligned object is naturally aligned.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

export Core.Bip143 (put32 put32_copy put32_zero fetch Slots hashes hash_changes hash_block blank
  blank_spec fetch_changes fetch_copy)

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The caller's transaction, script and amount in an RV64 call. -/
abbrev Operands (p : Permissions) (sp : Word) := Core.Bip143.Operands p.readable zone sp

/-- One output record in an RV64 call. -/
abbrev OutputRow (p : Permissions) (sp : Word) := Core.Bip143.OutputRow p.readable zone sp

/-- The prepared transaction hashes in an RV64 call. -/
abbrev Cached (p : Permissions) (sp : Word) := Core.Bip143.Cached p.readable zone sp

/-- The four objects read by the routine are aligned. -/
structure Aligned (tx row script amt : Word) : Prop where
  /-- The transaction. -/
  tx : tx.toNat % 8 = 0
  /-- The signed input record. -/
  row : row.toNat % 8 = 0
  /-- The script object. -/
  script : script.toNat % 8 = 0
  /-- The amount. -/
  amt : amt.toNat % 8 = 0

/-- A field at an offset that its size divides can be loaded. -/
theorem _root_.BtcLean.Impl.ISA.StackBlock.Foreign.word {p : Permissions} {sp a : Word} {o n : Nat}
    (h : Foreign p sp (a + BitVec.ofNat 64 o) n) (even : a.toNat % 8 = 0)
    (div : (BitVec.ofNat 64 o).toNat % n = 0 ∧ 8 % n = 0) :
    DataAccess p.readable (a + BitVec.ofNat 64 o) n := by
  have small : n ∣ 8 := Nat.dvd_of_mod_eq_zero div.2
  exact ⟨aligned_add (Nat.mod_eq_zero_of_dvd (small.trans (Nat.dvd_of_mod_eq_zero even)))
    div.1 (Nat.mod_eq_zero_of_dvd (small.trans (by decide))), h.1⟩

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
