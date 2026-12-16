import BtcLean.Impl.ISA.X86.ExecuteSigningResetTest

/-!
  # The linked SHA-256 constant stores

  Checked claims:
  * Four checked loads of immediate constants fill 32 bytes.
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

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The four stores construct the chaining state in adjacent words. -/
def resetWords (m : Memory) (ptr : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m ptr 0xbb67ae856a09e667)
    (ptr + 8) 0xa54ff53a3c6ef372) (ptr + 16) 0x9b05688c510e527f)
    (ptr + 24) 0x5be0cd191f83d9ab

/-- The SHA-256 branch writes the four packed initial words at
the received address and keeps that address in AX. -/
theorem resetStore
    (mapped : Mapped btcdAMD64ShaResetBase btcdAMD64ShaReset m)
    (ex : UserSpan p.executable btcdAMD64ShaResetBase btcdAMD64ShaReset.size)
    (write : UserSpan p.writable (r 0) 120) :
    CheckedArrives p ⟨btcdAMD64ShaResetBase + 63, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShaResetBase + 118 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 0 ∧
      t.mem = resetWords m (r 0)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, addZero]
  refine ⟨by simpa using write.field 0 8 (by decide), ?_⟩
  have a := mapped.afterStore 8 0xbb67ae856a09e667 (safe.storeField 0 8 (by decide))
  rw [BitVec.add_zero] at a
  x86_block a
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have b := a.afterStore 8 0xa54ff53a3c6ef372 (safe.storeField 8 8 (by decide))
  x86_block b
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have c := b.afterStore 8 0x9b05688c510e527f (safe.storeField 16 8 (by decide))
  x86_block c
  simp only [zeroAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
