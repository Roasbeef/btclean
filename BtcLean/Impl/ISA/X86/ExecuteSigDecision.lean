import BtcLean.Impl.ISA.X86.ExecuteClassifyCall

/-!
  # The legacy x86-64 CHECKSIG false branch

  Checked claims:
  * The measured NULLFAIL mask suffices without clearing other flags.
  * A nil Taproot context and clear flags permit a false result.
  * The actual conditional jumps and register writes supply the nil slice.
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

/-- A false result with no Taproot context and NULLFAIL disabled
selects the nil slice at the native publication site. -/
theorem sigFalseWith {bits : Word}
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (read : UserSpan p.readable vm 440) (engine : r 9 = vm)
    (result : (r 0).truncate 8 = 0) (legacy : readLE m (vm + 424) 8 = 0)
    (off : readLE m (vm + 0) 4 = bits)
    (mask : ((bits.truncate 32).zeroExtend 64).getLsbD 9 = false) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase + 2347, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeCheckSigBase + 2512 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 9 = vm ∧ t.regs 0 = 0 ∧ t.regs 1 = 0 ∧ t.mem = m) := by
  x86_block mapped
  rw [result, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, engine, legacy]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block mapped
  rw [result, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, engine, off]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by rw [mask]; decide)]
  x86_block mapped
  rw [result, ite_eq_right (by decide)]
  x86_block mapped
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, engine,
    rfl, rfl, rfl⟩

/-- The all-clear flag word permits the same empty result slice. -/
theorem sigFalse
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (read : UserSpan p.readable vm 440) (engine : r 9 = vm)
    (result : (r 0).truncate 8 = 0) (legacy : readLE m (vm + 424) 8 = 0)
    (off : readLE m (vm + 0) 4 = 0) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase + 2347, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeCheckSigBase + 2512 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 9 = vm ∧ t.regs 0 = 0 ∧ t.regs 1 = 0 ∧ t.mem = m) :=
  sigFalseWith mapped ex read engine result legacy off (by decide)

end BtcLean.Impl.ISA.X86.Execute
