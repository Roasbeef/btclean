import BtcLean.Impl.ISA.X86.ExecuteWireDigestLast

/-!
  # Transferring the x86-64 digest at +679

  Checked claims:
  * Both measured vector moves copy 32 bytes under the given disjoint ranges.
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

/-- Two checked loads and stores copy all 32 bytes.
The source and destination pointers remain in their original registers. -/
theorem wireDigestSigner {src dst : Word}
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (apart : DisjointRead dst 32 src 32)
    (read : UserSpan p.readable src 32) (write : UserSpan p.writable dst 32)
    (fromAddr : r 1 = src) (toAddr : r 0 = dst) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 679, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 697 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 1 = src ∧ t.regs 0 = dst ∧
      t.mem = copyFields m src dst 4) := by
  have safe := missesText write ex
  have img : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash
      (copyFields m src dst 0) := mapped
  iterate 2
    x86_block img
    simp only [zeroAdd, fromAddr, toAddr, BitVec.reduceAdd]
    apply copyRangeStep (k := 4) img safe apart read write (by decide) (by decide) (by decide)
      (copyFields_span _ _ _ _ 4 (by decide) (by decide))
    intro img
  exact ⟨(ex.2 697 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fromAddr, toAddr, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
