import BtcLean.Impl.ISA.X86.ExecuteVerifierSlice

/-!
  # The x86-64 verifier's capacity branch

  Checked claims:
  * Passing the actual signature bound reaches the record destination.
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

/-- A prefix within capacity avoids the bounds failure and the
original capacity becomes the signature argument's third word. -/
theorem checkPrefix
    (code : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size)
    (top : r 4 = sp + 8) (read : UserSpan p.readable sp 248)
    (size : readLE m (sp + 232#64) 8 = capacity)
    (fits : (r 10).toNat ≤ capacity.toNat) :
    CheckedArrives p ⟨btcdAMD64ParseBaseSigVerifierBase + 235, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ParseBaseSigVerifierBase + 252 ∧ t.regs = put r 8 capacity ∧
      t.mem = m ∧ t.fsBase = fs) := by
  x86_block code
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, size]
  rw [ite_eq_right (by simpa using fits)]
  exact ⟨Spend.xSlot read (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
