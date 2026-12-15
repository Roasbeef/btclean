import BtcLean.Impl.ISA.X86.ExecuteObjectSite

/-!
  # The x86-64 CHECKSIG caller tests the error

  Checked claims:
  * The nil tag reaches verification setup with the selected engine.
  * A non-nil tag reaches the error-handling path with both words.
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

/-- The caller reloads the engine and signature length and tests
the constructor's interface. On success the second jump sees
the same zero flag. -/
theorem objectBranch
    (code : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (top : r 4 = sp) (read : UserSpan p.readable sp 1104) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase + 2187, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeCheckSigBase + (if r 0 = 0 then 2318 else 2214) ∧
      t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 9 = readLE m (sp + 1096) 8 ∧ t.regs 3 = readLE m (sp + 352) 8 ∧
      t.regs 7 = r 0 ∧ t.regs 6 = r 3) := by
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), ?_⟩
  by_cases nil : r 0 = 0
  · rw [ite_eq_left nil, ite_eq_left (by rw [nil]; decide)]
    x86_block code
    rw [ite_eq_left (by rw [nil]; decide)]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, top,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right nil, ite_eq_right (by simpa using nil)]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, top,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
