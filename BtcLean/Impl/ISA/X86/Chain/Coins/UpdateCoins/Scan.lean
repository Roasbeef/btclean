import BtcLean.Impl.ISA.BlockImages.CoreCoinsAMD64
import BtcLean.Impl.ISA.RV64.Chain.TxScan
import BtcLean.Impl.ISA.X86.Chain.IsCoinBase

/-!
# The coinbase test inside `UpdateCoins` on x86-64

The function looks for a nonzero byte in the hash of the only input, four bytes in one
round. Then it looks at the number of the output.

Checked claims:

* `updateScan`: the code goes to the end of the function when the first input spends the null
  outpoint, and on to the loop otherwise.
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
abbrev updateScanKept : List Nat := [3, 4, 5, 6, 7, 8, 12, 14, 15, 48]

/-- The test is over. A null outpoint leads to the end of the function. -/
def UpdateScanned (b fs : Word) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.mem = heap ∧ t.fsBase = fs ∧ Keeps updateScanKept t.regs u ∧ t.regs 1 = 1#64 ∧
    (NullPoint heap b ∧ t.pc = coreAMD64UpdateCoinsBase + 614#64 ∨
      ¬NullPoint heap b ∧ t.pc = coreAMD64UpdateCoinsBase + 99#64)

set_option maxRecDepth 65536 in
/-- The byte `n` of the hash is not zero. -/
private theorem left {q : Nat → Word} (code : Linked p CoreCoinsAMD64.image heap)
    (kept : Keeps updateScanKept q u) (q2 : q 2 = b + 32#64) {n : Nat}
    (small : n < 32) (q0 : q 0 = b + BitVec.ofNat 64 n)
    (other : readLE heap (b + BitVec.ofNat 64 n) 1 ≠ 0#64) :
    Leads p lib ⟨coreAMD64UpdateCoinsBase + 732#64, q, g, heap, fs⟩
      (UpdateScanned b fs u heap) := by
  have code' := code .updateCoins
  x_run code' 99
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · exfalso
    clear * - yes small
    bv_omega
  · exact .done ⟨rfl, rfl, by dsimp only; x_keeps, by x_fact,
      .inr ⟨fun null => other (null.1 n small), rfl⟩⟩

set_option maxRecDepth 65536 in
/-- The rounds from the round `i` on. -/
private theorem rounds {i k : Nat} (count : i + k = 7) (code : Linked p CoreCoinsAMD64.image heap)
    (shown : Shown (reads p) 8 (b, 104)) {q : Nat → Word} {g : Flags}
    (kept : Keeps updateScanKept q u) (u12 : u 12 = b) (q2 : q 2 = b + 32#64)
    (q0 : q 0 = b + BitVec.ofNat 64 (4 * i))
    (zeros : ∀ j < 4 * i, readLE heap (b + BitVec.ofNat 64 j) 1 = 0#64) :
    Leads p lib ⟨coreAMD64UpdateCoinsBase + 727#64, q, g, heap, fs⟩
      (UpdateScanned b fs u heap) := by
  have at_ (j : Nat) : b + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      b + BitVec.ofNat 64 (4 * i + j) := by rw [← BitVec.ofNat_add]
  have q12 : q 12 = b := by x_fact
  have code' := code .updateCoins
  x_run code' 732
  simp only [byte_zero]
  refine leads_branch (fun zero => ?_) fun other => ?_
  · x_run code' 732
    simp only [byte_zero]
    refine leads_branch (fun one => ?_) fun other => ?_
    · x_run code' 732
      simp only [byte_zero]
      refine leads_branch (fun two => ?_) fun other => ?_
      · x_run code' 732
        simp only [byte_zero]
        refine leads_branch (fun three => ?_) fun other => ?_
        · have zeros := zeros_four zeros zero ((at_ 1) ▸ one) ((at_ 2) ▸ two) ((at_ 3) ▸ three)
          x_run code' 746 727
          refine leads_branch (fun yes => ?_) fun no => ?_
          · obtain rfl : i = 7 := by
              clear * - yes count q2
              bv_omega
            x_run code' 99 614
            refine leads_branch (fun null => ?_) fun other => ?_
            · x_run code' 99 614
              exact .done ⟨rfl, rfl, by dsimp only; x_keeps, by x_fact,
                .inl ⟨⟨zeros, (ones_four _).mp null⟩, rfl⟩⟩
            · exact .done ⟨rfl, rfl, by dsimp only; x_keeps, by x_fact,
                .inr ⟨fun yes => other ((ones_four _).mpr yes.2), rfl⟩⟩
          · have : i ≠ 7 := by rintro rfl; exact no rfl
            refine rounds (i := i + 1) (k := k - 1) (by omega) code shown (by x_keeps) u12
              (by x_fact) (by x_fact) zeros
        · x_run code' 732
          refine left code (by x_keeps) (by x_fact) (n := 4 * i + 3) (by omega) ?_
            (at_ 3 ▸ other)
          x_fact
          exact at_ 3
      · x_run code' 732
        refine left code (by x_keeps) (by x_fact) (n := 4 * i + 2) (by omega) ?_
          (at_ 2 ▸ other)
        x_fact
        exact at_ 2
    · x_run code' 732
      refine left code (by x_keeps) (by x_fact) (n := 4 * i + 1) (by omega) ?_
        (at_ 1 ▸ other)
      x_fact
      exact at_ 1
  · exact left code (by x_keeps) (by x_fact) (n := 4 * i) (by omega) (by x_fact) other
termination_by k

/-- The coinbase test on the only input at `b`. -/
theorem updateScan (code : Linked p CoreCoinsAMD64.image heap) (shown : Shown (reads p) 8 (b, 104))
    (u12 : u 12 = b) (u2 : u 2 = b + 32#64) (u0 : u 0 = b) :
    Leads p lib ⟨coreAMD64UpdateCoinsBase + 727#64, u, g, heap, fs⟩ (UpdateScanned b fs u heap) :=
  rounds (i := 0) (k := 7) rfl code shown (fun _ _ => rfl) u12 u2
    (u0.trans (BitVec.add_zero b).symm) fun j no => absurd no (Nat.not_lt_zero j)

end BtcLean.Impl.ISA.X86.Chain
