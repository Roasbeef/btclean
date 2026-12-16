import BtcLean.Impl.ISA.X86.ExecuteCompactShort
import BtcLean.Impl.ISA.X86.ExecuteCompactMedium
import BtcLean.Impl.ISA.X86.ExecuteCompactWide

/-!
  # The three CompactSize writer sites

  Checked claims:
  * Each indirect call uses the live writer slot and pushes its measured return address.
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

/-- The number of delivered bytes for the three bounded count forms. -/
def compactSize (n : Word) : Word :=
  if n.toNat < 253 then 1 else if n.toNat < 2 ^ 16 then 3 else 5

/-- The selected method load follows the corresponding buffer stores. -/
def compactSite (n : Word) : Word :=
  if n.toNat < 253 then 54 else if n.toNat < 2 ^ 16 then 122 else 190

/-- Each dispatch pushes its own continuation into the body of WriteVarIntBuf. -/
def compactLink (n : Word) : Word := btcdAMD64WriteVarIntBufBase + (compactSite n + 20)

/-- All three checked calls obtain their destination from the writer
interface method, set the matching length and push the matching link. -/
theorem compactCall
    (mapped : Mapped btcdAMD64WriteVarIntBufBase btcdAMD64WriteVarIntBuf m)
    (ex : UserSpan p.executable btcdAMD64WriteVarIntBufBase btcdAMD64WriteVarIntBuf.size)
    (read : UserSpan p.readable (r 0 + 24) 8)
    (write : UserSpan p.writable (sp - 8) 8)
    (top : r 4 = sp) (method : readLE m (r 0 + 24) 8 = btcdAMD64ShaWriteBase) :
    CheckedArrives p ⟨btcdAMD64WriteVarIntBufBase + compactSite (r 7), r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShaWriteBase ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 3 ∧ t.regs 3 = r 6 ∧ t.regs 1 = compactSize (r 7) ∧
      t.regs 7 = r 9 ∧ t.regs 2 = btcdAMD64ShaWriteBase ∧
      t.mem = storeLE 8 m (sp - 8) (compactLink (r 7))) := by
  unfold compactLink compactSite compactSize
  by_cases small : (r 7).toNat < 253
  · simp only [ite_eq_left small]
    x86_block mapped
    simp only [zeroAdd, top, method]
    exact ⟨read, write, by dsimp only; decide, _, .refl, by repeat' constructor⟩
  simp only [ite_eq_right small]
  by_cases med : (r 7).toNat < 2 ^ 16
  · simp only [ite_eq_left med]
    x86_block mapped
    simp only [zeroAdd, top, method]
    exact ⟨read, write, by dsimp only; decide, _, .refl, by repeat' constructor⟩
  simp only [ite_eq_right med]
  x86_block mapped
  simp only [zeroAdd, top, method]
  exact ⟨read, write, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
