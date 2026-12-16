import BtcLean.Impl.ISA.X86.ExecuteWireDeferReturn

/-!
  # The x86-64 method argument after the serializer return

  Checked claims:
  * The checked nil branch copies the measured four-byte method into its argument slot.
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

/-- The nil transaction result selects the actual load and four-byte
copy. The writer arguments remain in the earlier stack slots. -/
theorem wireTagLoad
    (mapped : Mapped btcdAMD64CalcSignatureHashFuncBase btcdAMD64CalcSignatureHashFunc m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashFuncBase
      btcdAMD64CalcSignatureHashFunc.size)
    (read : UserSpan p.readable sp 88)
    (write : UserSpan p.writable sp 88)
    (top : r 4 = sp) (ok : r 0 = 0) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashFuncBase + 60, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashFuncBase + 77 ∧ t.regs 4 = sp ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = storeLE 4 m (sp + 52) (((readLE m (sp + 48) 4).truncate 32).zeroExtend 64)) := by
  x86_block mapped
  rw [ok, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, top]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide),
    by dsimp only; decide, _, .refl, rfl, top, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
