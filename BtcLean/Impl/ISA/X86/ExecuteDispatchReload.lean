import BtcLean.Impl.ISA.X86.ExecuteDispatchReturn

/-!
  # Reloading the checked signature handler

  Checked claims:
  * The two actual caller slots are read before branching on AL.
  * The returned verification bit and memory remain unchanged.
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

/-- The two saved arguments are reloaded on the verified negative
path. The handler reaches the earlier false test with AX still zero. -/
theorem dispatchReload
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (width : UserSpan p.readable (r 4 + 352) 8)
    (recv : UserSpan p.readable (r 4 + 1096) 8)
    (no : r 0 = 0) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase + 2331, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeCheckSigBase + 2347 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = 0 ∧ t.regs 3 = readLE m (r 4 + 352) 8 ∧
      t.regs 9 = readLE m (r 4 + 1096) 8 ∧ t.mem = m) := by
  x86_block mapped 2347
  simp only [zeroAdd]
  exact ⟨width, recv, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    no, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
