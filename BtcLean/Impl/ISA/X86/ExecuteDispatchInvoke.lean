import BtcLean.Impl.ISA.X86.ExecuteDispatchKind

/-!
  # The linked ECDSA call

  Checked claims:
  * The nine actual words supply the signature primitive and the
    caller pushes its linked return address.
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

/-- The three slices are loaded from the checker record in the
order of the actual ECDSA calling convention. -/
def DispatchArgs (m : Memory) (ptr : Word) (q : Nat → Word) : Prop :=
  q 0 = readLE m (ptr + 8) 8 ∧
  q 3 = readLE m (ptr + 16) 8 ∧
  q 1 = readLE m (ptr + 24) 8 ∧
  q 7 = readLE m (ptr + 32) 8 ∧
  q 6 = readLE m (ptr + 40) 8 ∧
  q 8 = readLE m (ptr + 48) 8 ∧
  q 9 = readLE m (ptr + 80) 8 ∧
  q 10 = readLE m (ptr + 88) 8 ∧
  q 11 = readLE m (ptr + 96) 8

/-- The loaded key, signature and digest are the nine arguments
of the linked check. The CALL also pushes the +113 link. -/
theorem dispatchInvoke
    (mapped : Mapped btcdAMD64VerifySigCheckBase btcdAMD64VerifySigCheck m)
    (ex : UserSpan p.executable btcdAMD64VerifySigCheckBase btcdAMD64VerifySigCheck.size)
    (write : UserSpan p.writable sp 8)
    (read : UserSpan p.readable (r 0) 104)
    (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64VerifySigCheckBase + 69, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ECDSAVerifyBase ∧ t.regs 4 = sp ∧
      t.mem = storeLE 8 m sp (btcdAMD64VerifySigCheckBase + 113) ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ DispatchArgs m (r 0) t.regs) := by
  x86_block mapped
  simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  iterate 9 refine ⟨Spend.xSlot read (by decide), ?_⟩
  exact ⟨write, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
