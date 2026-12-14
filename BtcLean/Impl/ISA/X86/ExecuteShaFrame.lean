import BtcLean.Impl.ISA.X86.ExecuteShaCall

/-!
  # The x86-64 Hash160 stack at the SHA-256 call

  Checked claims:
  * The two overlapping MOVUPS stores clear all twenty bytes of
    the return area and leave the allocation pointer intact.
  * Link slots for Hash160 and Sum256 coexist with the saved
    base pointer and the selected key's data address.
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

open BtcLean.Impl.Btcd.RiscV (readLE_store64)

/-- The complete prologue only touches this caller's frame. -/
theorem shaStores_framed (m : Memory) (sp bp ptr : Word) :
    Framed m (shaStores m sp bp ptr) sp 448 := by
  unfold shaStores
  iterate 7 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- All return links and spills agree with their origins. -/
theorem shaStores_saved (m : Memory) (sp bp ptr : Word) :
    let out := shaStores m sp bp ptr
    readLE out (sp + 160) 8 = btcdAMD64Hash160Base + 48 ∧
    readLE out (sp + 280) 8 = bp ∧
    readLE out (sp + 288) 8 = readLE m (sp + 288) 8 ∧
    readLE out (sp + 320) 8 = ptr ∧
    readLE out (sp + 384) 8 = readLE m (sp + 384) 8 ∧
    readLE out (sp + 400) 8 = readLE m (sp + 400) 8 := by
  simp (disch := decide) only [shaStores, DisjointRead.read_field, readLE_store64, and_self]

/-- The unaligned stores at offsets 296 and 300 clear every byte in
the caller's result area, independent of the initial memory. -/
theorem shaStores_zero (m : Memory) (sp bp ptr : Word) (j : Nat) (hj : j < 20) :
    shaStores m sp bp ptr (sp + 296 + word j) = 0 := by
  have delta (y : Word) : (sp + (296 + word j) - (sp + y)).toNat =
      (2 ^ 64 - y.toNat + (296 + j)) % 2 ^ 64 := by
    rw [← BitVec.sub_sub, BitVec.add_comm sp _, BitVec.add_sub_cancel, BitVec.toNat_sub]
    have lt : (296 + word j : Word).toNat = 296 + j := by
      rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
      change (296 + j % 2 ^ 64) % 2 ^ 64 = 296 + j
      omega
    rw [lt]
  simp only [shaStores, storeLE, BitVec.add_assoc, delta]
  split_ifs <;> first | rfl | simp at * <;> omega

end BtcLean.Impl.ISA.X86.Execute
