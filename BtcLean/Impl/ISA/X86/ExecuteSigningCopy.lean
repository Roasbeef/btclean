import BtcLean.Impl.ISA.X86.ExecuteSigningLocal

/-!
  # Preparing the working transaction in the signing caller

  Checked claims:
  * The two address selections and four vector transfers carry
    all 64 bytes from the temporary into the working area.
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

/-- The signing caller selects the adjacent disjoint source
and destination areas within the current helper activation. -/
theorem signingCopyStart
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 211, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 224 ∧
      t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧
      t.regs 47 = r 47 ∧ t.regs 2 = sp + 72 ∧ t.regs 6 = sp + 144 ∧ t.mem = m) := by
  x86_block mapped 224
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨(ex.2 224 (by decide +kernel)).1, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

/-- The four moves copy every header word into the working area
while leaving the stack, thread and reserved vector unchanged. -/
theorem signingCopy {src dst : Word}
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (apart : DisjointRead dst 64 src 64)
    (read : UserSpan p.readable src 64) (write : UserSpan p.writable dst 64)
    (fromAddr : r 6 = src) (toAddr : r 2 = dst) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 224, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 262 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧
      t.regs 47 = r 47 ∧
      t.mem = copyFields m src dst 8) := by
  have safe := missesText write ex
  have img : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash
      (copyFields m src dst 0) := mapped
  iterate 4
    x86_block img
    simp only [zeroAdd, fromAddr, toAddr, BitVec.reduceAdd]
    apply copyRangeStep (k := 8) img safe apart read write (by decide) (by decide) (by decide)
      (copyFields_span _ _ _ _ 8 (by decide) (by decide))
    intro img
  exact ⟨(ex.2 262 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
