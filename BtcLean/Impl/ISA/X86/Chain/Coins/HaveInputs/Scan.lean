import BtcLean.Impl.ISA.BlockImages.CoreCoinsAMD64
import BtcLean.Impl.ISA.RV64.Chain.TxScan
import BtcLean.Impl.ISA.X86.Chain.IsCoinBase

/-!
# The coinbase test inside `HaveInputs` on x86-64

The function looks for a nonzero byte in the hash of the first input, four bytes in one
round. Then it looks at the number of the output. On the way it sets the index of its
loop to zero.

Checked claims:

* `haveScan`: the code tells whether the first input spends the null outpoint.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (NullPoint ZeroHash zeros_four)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {b fs : Word} {g : Flags} {u : Nat → Word}
  {heap : Memory}

/-- The registers that the test leaves alone. -/
abbrev haveScanKept : List Nat := [1, 3, 4, 5, 7, 13, 14, 15, 48]

/-- The test is over. The function returns true for the null outpoint, or it starts its loop. -/
def HaveScanned (b fs : Word) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.mem = heap ∧ t.fsBase = fs ∧ Keeps haveScanKept t.regs u ∧
    (t.pc = coreAMD64HaveInputsBase + 72#64 ∧ ¬NullPoint heap b ∧ t.regs 12 = 0#64 ∧
        t.regs 2 = 0#64 ∨
      t.pc = coreAMD64HaveInputsBase + 304#64 ∧ NullPoint heap b)

set_option maxRecDepth 65536 in
/-- The byte `n` of the hash is not zero. -/
private theorem left {q : Nat → Word} (code : Linked p CoreCoinsAMD64.image heap)
    (kept : Keeps haveScanKept q u) (q6 : q 6 = b + 32#64) {n : Nat} (small : n < 32)
    (q0 : q 0 = b + BitVec.ofNat 64 n) (other : readLE heap (b + BitVec.ofNat 64 n) 1 ≠ 0#64) :
    Leads p lib ⟨coreAMD64HaveInputsBase + 272#64, q, g, heap, fs⟩ (HaveScanned b fs u heap) := by
  have code' := code .haveInputs
  x_run code' 72 286
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · exfalso
    clear * - yes small
    bv_omega
  · exact .done ⟨rfl, rfl, by dsimp only; x_keeps, .inl ⟨rfl, fun null => other (null.1 n small),
      by x_fact, by x_fact⟩⟩

set_option maxRecDepth 65536 in
/-- The rounds from the round `i` on. -/
private theorem rounds {i k : Nat} (count : i + k = 7) (code : Linked p CoreCoinsAMD64.image heap)
    (shown : Shown (reads p) 8 (b, 104)) {q : Nat → Word} {g : Flags}
    (kept : Keeps haveScanKept q u) (u1 : u 1 = b) (q6 : q 6 = b + 32#64)
    (q0 : q 0 = b + BitVec.ofNat 64 (4 * i))
    (zeros : ∀ j < 4 * i, readLE heap (b + BitVec.ofNat 64 j) 1 = 0#64) :
    Leads p lib ⟨coreAMD64HaveInputsBase + 267#64, q, g, heap, fs⟩ (HaveScanned b fs u heap) := by
  have at_ (j : Nat) : b + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      b + BitVec.ofNat 64 (4 * i + j) := by rw [← BitVec.ofNat_add]
  have q1 : q 1 = b := by x_fact
  have code' := code .haveInputs
  x_run code' 272
  simp only [byte_zero]
  refine leads_branch (fun zero => ?_) fun other => ?_
  · x_run code' 272
    simp only [byte_zero]
    refine leads_branch (fun one => ?_) fun other => ?_
    · x_run code' 272
      simp only [byte_zero]
      refine leads_branch (fun two => ?_) fun other => ?_
      · x_run code' 272
        simp only [byte_zero]
        refine leads_branch (fun three => ?_) fun other => ?_
        · have zeros := zeros_four zeros zero ((at_ 1) ▸ one) ((at_ 2) ▸ two) ((at_ 3) ▸ three)
          x_run code' 286 267
          refine leads_branch (fun yes => ?_) fun no => ?_
          · obtain rfl : i = 7 := by
              clear * - yes count
              bv_omega
            x_run code' 72 304
            simp only [ones_four]
            refine leads_branch (fun yes => ?_) fun no => ?_
            · x_run code' 304
              exact .done ⟨rfl, rfl, by dsimp only; x_keeps, .inr ⟨rfl, zeros, yes⟩⟩
            · exact .done ⟨rfl, rfl, by dsimp only; x_keeps, .inl ⟨rfl, fun null => no null.2,
                by x_fact, by x_fact⟩⟩
          · have : i ≠ 7 := by rintro rfl; exact no rfl
            refine rounds (i := i + 1) (k := k - 1) (by omega) code shown (by x_keeps) u1
              (by x_fact) (by x_fact) zeros
        · x_run code' 272
          refine left code (by x_keeps) (by x_fact) (n := 4 * i + 3) (by omega) ?_ (at_ 3 ▸ other)
          x_fact
          exact at_ 3
      · x_run code' 272
        refine left code (by x_keeps) (by x_fact) (n := 4 * i + 2) (by omega) ?_ (at_ 2 ▸ other)
        x_fact
        exact at_ 2
    · x_run code' 272
      refine left code (by x_keeps) (by x_fact) (n := 4 * i + 1) (by omega) ?_ (at_ 1 ▸ other)
      x_fact
      exact at_ 1
  · exact left code (by x_keeps) (by x_fact) (n := 4 * i) (by omega) (by x_fact) other
termination_by k

/-- The coinbase test on the first input at `b`. -/
theorem haveScan (code : Linked p CoreCoinsAMD64.image heap) (shown : Shown (reads p) 8 (b, 104))
    (u1 : u 1 = b) (u6 : u 6 = b + 32#64) (u0 : u 0 = b) :
    Leads p lib ⟨coreAMD64HaveInputsBase + 267#64, u, g, heap, fs⟩ (HaveScanned b fs u heap) :=
  rounds (i := 0) (k := 7) rfl code shown (fun _ _ => rfl) u1 u6
    (u0.trans (BitVec.add_zero b).symm) fun j no => absurd no (Nat.not_lt_zero j)

end BtcLean.Impl.ISA.X86.Chain
