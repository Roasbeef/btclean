import BtcLean.Impl.ISA.X86.ExecuteWireTagJump

/-!
  # The selected x86-64 uint32 size

  Checked claims:
  * The matching type descriptor returns the exact four-byte size and nil slice.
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

/-- The descriptor matches the selected case. The helper returns
length four and three zero words to the reached calling instruction. -/
theorem wireTagResult (link : Word)
    (mapped : Mapped btcdAMD64BinaryDataSizeBase btcdAMD64BinaryDataSize m)
    (ex : UserSpan p.executable btcdAMD64BinaryDataSizeBase btcdAMD64BinaryDataSize.size)
    (read : UserSpan p.readable sp 8) (top : r 4 = sp)
    (typ : r 0 = btcdAMD64Uint32TypeBase)
    (ret : readLE m sp 8 = link) (canonical : link.toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64BinaryDataSizeBase + 588, r, f, m, fs⟩
      (fun t => t.pc = link ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧
        t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
        t.mem = m ∧ t.regs 0 = 4 ∧ t.regs 3 = 0 ∧ t.regs 1 = 0 ∧ t.regs 7 = 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64BinaryDataSizeBase
        btcdAMD64BinaryDataSize.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [typ, ite_eq_right (by decide)]
  x86_block mapped
  simp only [top]
  exact ⟨read, by erw [ret]; exact canonical, ret, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
