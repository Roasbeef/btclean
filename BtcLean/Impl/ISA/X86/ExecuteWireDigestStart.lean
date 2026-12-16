import BtcLean.Impl.ISA.X86.ExecuteWireSecond
import BtcLean.Impl.ISA.X86.ExecuteCloneByte

/-!
  # The x86-64 driver result addresses

  Checked claims:
  * The measured stack cursor supplies the first digest, temporary and caller addresses.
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

/-- The driver's first pair of moves reads the stack digest and
writes the adjacent temporary at RSP+56. -/
theorem wireDriverFirst
    (mapped : Mapped btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw m)
    (ex : UserSpan p.executable btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw.size) :
    CheckedArrives p ⟨btcdAMD64DoubleHashRawBase + 187, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DoubleHashRawBase + 195 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 6 = r 4 ∧ t.regs 1 = r 4 + 56 ∧
      t.mem = m) := by
  x86_block mapped 195
  simp only [zeroAdd]
  exact ⟨(ex.2 195 (by decide +kernel)).1, _, .refl, by repeat' constructor⟩

/-- The second transfer uses the retained CX pointer and the
actual caller result address at RSP+112. -/
theorem wireDriverLast
    (mapped : Mapped btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw m)
    (ex : UserSpan p.executable btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw.size) :
    CheckedArrives p ⟨btcdAMD64DoubleHashRawBase + 213, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DoubleHashRawBase + 218 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 1 = r 1 ∧
      t.regs 6 = r 4 + 112 ∧ t.mem = m) := by
  x86_block mapped 218
  simp only [zeroAdd]
  exact ⟨(ex.2 218 (by decide +kernel)).1, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
