import BtcLean.Impl.ISA.X86.ExecuteConstructorSites

/-!
  # The x86-64 constructor's two local record addresses

  Checked claims:
  * The two real address calculations select disjoint local records
    and preserve the enclosing parser's error pair.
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

/-- The first destination starts 280 bytes above the parser result. -/
theorem pointUpper (code : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier.size)
    (top : r 4 = sp) :
    CheckedArrives p ⟨btcdAMD64NewBaseSigVerifierBase + 143, r, f, m, fs⟩ (fun u =>
      u.pc = btcdAMD64NewBaseSigVerifierBase + 154 ∧ u.mem = m ∧
      u.regs 4 = sp ∧ u.regs 5 = r 5 ∧ u.regs 14 = r 14 ∧ u.fsBase = fs ∧
      u.regs 46 = r 46 ∧ u.regs 47 = r 47 ∧ u.regs 0 = r 0 ∧ u.regs 3 = r 3 ∧
      u.regs 10 = sp ∧ u.regs 2 = sp + 280) := by
  x86_block code 154
  simp only [top, zeroAdd]
  exact ⟨(ex.2 154 (by decide +kernel)).1, _, .refl,
    rfl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The second copy reads the upper record and writes the adjacent
112-byte result immediately below it. -/
theorem pointLower (code : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier.size)
    (top : r 4 = sp) :
    CheckedArrives p ⟨btcdAMD64NewBaseSigVerifierBase + 222, r, f, m, fs⟩ (fun u =>
      u.pc = btcdAMD64NewBaseSigVerifierBase + 230 ∧ u.mem = m ∧
      u.regs 4 = sp ∧ u.regs 5 = r 5 ∧ u.regs 14 = r 14 ∧ u.fsBase = fs ∧
      u.regs 46 = r 46 ∧ u.regs 47 = r 47 ∧ u.regs 0 = r 0 ∧ u.regs 3 = r 3 ∧
      u.regs 2 = r 2 ∧ u.regs 11 = sp + 168) := by
  x86_block code 230
  simp only [top, zeroAdd]
  exact ⟨(ex.2 230 (by decide +kernel)).1, _, .refl,
    rfl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
