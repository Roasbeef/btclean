import BtcLean.Impl.ISA.X86.ExecuteHashInstall
import BtcLean.Impl.ISA.X86.ExecuteDupStore

/-!
  # The x86-64 HASH160 capacity test

  Checked claims:
  * The handler reloads the saved engine and takes the spare-slot
    path on the actual main stack, with the digest pointer retained.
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

/-- The spare-slot check reads all three stack words and keeps
the existing copy of the allocated result pointer. -/
theorem hashRoom {slots : Nat}
    (mapped : Mapped btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160 m)
    (ex : UserSpan p.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)
    (read : UserSpan p.readable sp 448) (engine : UserSpan p.readable vm 440)
    (top : r 4 = sp + 296) (recv : readLE m (sp + 440#64) 8 = vm)
    (head : SliceAt m (vm + 288) main (word d) (word slots))
    (room : d < slots) (fits : slots < 2 ^ 63) :
    CheckedArrives p ⟨btcdAMD64OpcodeHash160Base + 129, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeHash160Base + 251 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 2 = vm ∧ t.regs 0 = main ∧ t.regs 6 = word (d+1) ∧
      t.regs 1 = r 1 ∧ t.mem = m) := by
  have data : readLE m (vm + 288) 8 = main := by simpa using head.1
  have depth : readLE m (vm + 296) 8 = word d := by simpa [BitVec.add_assoc] using head.2.1
  have max : readLE m (vm + 304) 8 = word slots := by simpa [BitVec.add_assoc] using head.2.2
  have next : word d + 1 = word (d + 1) := (BitVec.ofNat_add d 1).symm
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, recv, data, depth, max, next]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot engine (by decide),
    Spend.xSlot engine (by decide), Spend.xSlot engine (by decide), ?_⟩
  rw [ite_eq_left (by
    rw [Bool.not_eq_true', decide_eq_false_iff_not]
    simp only [word, BitVec.toNat_ofNat]
    omega)]
  refine ⟨?_, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
