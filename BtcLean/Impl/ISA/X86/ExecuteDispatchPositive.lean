import BtcLean.Impl.ISA.X86.ExecuteDispatchReturn

/-!
  # The x86-64 CHECKSIG true branch

  Checked claims:
  * The nonzero result takes both true branches and calls the one-byte allocator.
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

/-- Both tests of AL succeed after the signature call. The reached
allocator entry carries the actual one-byte type and the +2493 link. -/
theorem dispatchPositive
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (width : UserSpan p.readable (r 4 + 352) 8)
    (recv : UserSpan p.readable (r 4 + 1096) 8)
    (write : UserSpan p.writable sp 8) (top : r 4 = sp + 8)
    (yes : r 0 = 1) :
    CheckedArrives p ⟨btcdAMD64OpcodeCheckSigBase + 2331, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewObjectBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = btcdAMD64TrueTypeBase ∧ t.regs 3 = readLE m (r 4 + 352) 8 ∧
      t.regs 9 = readLE m (r 4 + 1096) 8 ∧
      t.mem = storeLE 8 m sp (btcdAMD64OpcodeCheckSigBase + 2493)) := by
  x86_block mapped
  simp only [zeroAdd, yes]
  refine ⟨width, recv, ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block mapped
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  exact ⟨write, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
