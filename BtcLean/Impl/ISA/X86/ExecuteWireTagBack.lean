import BtcLean.Impl.ISA.X86.ExecuteWireTagBytes

/-!
  # The x86-64 little-endian method return

  Checked claims:
  * The measured return address and saved base restore the enclosing caller frame.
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

/-- The checked return uses the saved caller BP and link.
The transaction and allocated word are unchanged in memory. -/
theorem wireTagBack (link : Word)
    (mapped : Mapped btcdAMD64PutUint32Base btcdAMD64PutUint32 m)
    (ex : UserSpan p.executable btcdAMD64PutUint32Base btcdAMD64PutUint32.size)
    (read : UserSpan p.readable sp 16) (top : r 4 = sp)
    (ret : readLE m (sp + 8) 8 = link)
    (canonical : link.toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64PutUint32Base + 22, r, f, m, fs⟩
      (fun t => t.pc = link ∧ t.regs 4 = sp + 16 ∧ t.regs 5 = readLE m (sp + 0) 8 ∧
        t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
        t.mem = m) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64PutUint32Base btcdAMD64PutUint32.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [top, BitVec.reduceAdd]
  exact ⟨by simpa using read.field 0 8 (by decide), Spend.xSlot read (by decide),
    by erw [ret]; exact canonical, ret, by repeat' first | constructor | simp⟩

end BtcLean.Impl.ISA.X86.Execute
