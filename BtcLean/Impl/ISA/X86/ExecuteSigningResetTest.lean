import BtcLean.Impl.ISA.X86.ExecuteSigningResetCall

/-!
  # The digest variant test

  Checked claims:
  * The byte at receiver offset 112 selects the SHA-256 entry.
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

/-- A zero variant byte takes the SHA-256 branch at +63,
without changing any registers or memory. -/
theorem resetSHA256
    (mapped : Mapped btcdAMD64ShaResetBase btcdAMD64ShaReset m)
    (ex : UserSpan p.executable btcdAMD64ShaResetBase btcdAMD64ShaReset.size)
    (read : UserSpan p.readable (r 0) 120) (flag : m (r 0 + 112) = 0) :
    CheckedArrives p ⟨btcdAMD64ShaResetBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShaResetBase + 63 ∧ t.regs = r ∧ t.fsBase = fs ∧ t.mem = m) := by
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [show readLE m (r 0 + 112) 1 = 0 by
    simp only [readLE, BitVec.add_zero, flag]
    rfl]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
