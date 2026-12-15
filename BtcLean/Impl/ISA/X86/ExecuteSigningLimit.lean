import BtcLean.Impl.ISA.X86.ExecuteSigningSplit

/-!
  # Restricting the output slice

  Checked claims:
  * NONE writes zero and enters the sequence loop.
  * SINGLE keeps outputs through the selected index and starts at row zero.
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

/-- NONE clears only the output count. It then reloads the input
length and starts the sequence cursor at zero. -/
theorem signingNone
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (read : UserSpan p.readable sp 304) (write : UserSpan p.writable sp 304)
    (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 458, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 897 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 10 = r 10 ∧ t.regs 0 = 0 ∧ t.regs 1 = readLE m (sp + 88) 8 ∧
      t.mem = storeLE 8 m (sp + 112) 0) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have img := mapped.afterStore 8 0 (safe.storeField 112 8 (by decide))
  x86_block img
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), (ex.2 897 (by decide +kernel)).1,
    _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  exact DisjointRead.read_field _ _ _ _ _ _ _ (by decide)

/-- In-range SINGLE checks the saved capacity against the selected
index plus one, writes that count and initializes the blanking cursor. -/
theorem signingLimit
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (read : UserSpan p.readable sp 304) (write : UserSpan p.writable sp 304)
    (top : r 4 = sp + 8) (room : (r 10 + 1).toNat ≤ (readLE m (sp + 120) 8).toNat) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 485, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 736 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 10 = r 10 ∧ t.regs 0 = 0 ∧
      t.mem = storeLE 8 m (sp + 112) (r 10 + 1)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  erw [ite_eq_right (by simpa using room)]
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have img := mapped.afterStore 8 (r 10 + 1) (safe.storeField 112 8 (by decide))
  x86_block img
  exact ⟨(ex.2 736 (by decide +kernel)).1, _, .refl, rfl, top, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
