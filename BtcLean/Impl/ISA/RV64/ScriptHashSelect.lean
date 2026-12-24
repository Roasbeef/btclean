import BtcLean.Impl.ISA.RV64.ExecuteFinish
import BtcLean.Impl.ISA.RV64.SavedStackCopy

/-!
  # Step selects the script at any index on RV64

  Step loads the slice of the next script through the engine. The plain switch
  has two scripts. After a P2SH locking script there are three, and the array
  can be a new one.

  Checked claims:
  * For any index below the number of scripts, Step loads the version and the
    three fields of a nonempty script and clears the last code separator.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {vm arr data len cap : Word} {k c : Nat}

private theorem scaled (k : Nat) : (24 : Word) * word k = word (24 * k) := by
  rw [word, word, BitVec.ofNat_mul]; rfl

private theorem unsigned (lt : k < c) (few : c < 2 ^ 31) : (word k).toNat < (word c).toNat := by
  rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Step loads the script at index `k` of `c`. -/
theorem selectScript (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (engine : r 5 = vm) (index : readLE m (vm + 152) 8 = word k)
    (count : readLE m (vm + 136) 8 = word c) (lt : k < c) (few : c < 2 ^ 31)
    (ptr : readLE m (vm + 128) 8 = arr) (version : readLE m (vm + 80) 2 = 0)
    (header : SliceAt m (arr + word (24 * k)) data len cap) (notEmpty : len ≠ 0)
    (apart : DisjointRead vm 440 arr (24 * c))
    (array : Span p.readable arr (24 * c)) (aligned : arr.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 814, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + 982 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 5 = 0 ∧ t.regs 9 = 0 ∧ t.regs 10 = 0 ∧
      t.regs 7 = data ∧ t.regs 8 = len ∧ t.regs 6 = cap ∧ t.mem = storeLE 8 m (vm + 168) 0 := by
  have less := below lt few
  have less' := unsigned lt few
  have fit : (word (24 * k)).toNat + 24 ≤ 24 * c := by
    rw [word, BitVec.toNat_ofNat]; omega
  have row : Span p.readable (arr + word (24 * k)) 24 := array.field (24 * k) 24 (by omega)
  have rowAligned : (arr + word (24 * k)).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]; omega
  have rowApart : DisjointRead vm 440 (arr + word (24 * k)) 24 := apart.field (24 * k) 24 (by omega)
  obtain ⟨d0, d1, d2⟩ := header
  rw [plus_zero] at d0
  simp only [BitVec.ofNat_eq_ofNat] at index count ptr version d1 d2
  rv_window mapped ex
  simp only [engine, BitVec.ofNat_eq_ofNat, index, count]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact not_le.mpr less)]
  rv_window mapped ex
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact not_le.mpr less')]
  rv_window mapped ex
  have cell (off : Word) (fits : off.toNat + 8 ≤ 24) (even : off.toNat % 8 = 0) :
      DataAccess p.readable (arr + word (24 * k) + off) 8 :=
    Spend.rvSlot row rowAligned fits (by decide) even
  have place (off : Word) : arr + (word k * 24#64 + off) = arr + word (24 * k) + off := by
    rw [BitVec.mul_comm, show 24#64 * word k = word (24 * k) from scaled k, BitVec.add_assoc]
  simp only [engine, BitVec.ofNat_eq_ofNat, ptr] at cell ⊢
  rw [place, d1]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    cell 8 (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by simpa using notEmpty)]
  rv_window mapped ex
  simp only [engine, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have last := mapped.afterStore 8 0 (safe.storeField 168 8 (by decide))
  have engineRead (off : Word) (n : Nat)
      (gap : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i - 168).toNat) :
      readLE (storeLE 8 m (vm + 168#64) 0) (vm + off) n = readLE m (vm + off) n :=
    (DisjointRead.atOffsets vm gap).read_store _ _
  have rowRead (off : Word) (fits : off.toNat + 8 ≤ 24) :
      readLE (storeLE 8 m (vm + 168#64) 0) (arr + word (24 * k) + off) 8 =
        readLE m (arr + word (24 * k) + off) 8 := by
    refine DisjointRead.read_store ?_ _ _
    have h := (rowApart.storeField 168 8 (by decide)).field off.toNat 8 fits
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  have index' := (engineRead 152 8 (by decide)).trans index
  have count' := (engineRead 136 8 (by decide)).trans count
  have ptr' := (engineRead 128 8 (by decide)).trans ptr
  have version' := (engineRead 80 2 (by decide)).trans version
  have head0 := rowRead 0 (by decide)
  rw [plus_zero, d0] at head0
  have head1 := (rowRead 8 (by decide)).trans d1
  have head2 := (rowRead 16 (by decide)).trans d2
  simp only [BitVec.ofNat_eq_ofNat] at index' count' ptr' version' head0 head1 head2
  rv_window last ex
  simp only [engine, BitVec.ofNat_eq_ofNat, index', count']
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact not_le.mpr less)]
  rv_window last ex
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact not_le.mpr less')]
  rv_window last ex
  have half : DataAccess p.readable (vm + 80) 2 := by
    have even := (Spend.rvSlot (off := 80) (n := 8) read align (by decide) (by decide)
      (by decide)).1
    exact ⟨by omega, read.field 80 2 (by decide)⟩
  have base : word k * 24#64 + arr = arr + word (24 * k) := by
    rw [BitVec.mul_comm, show 24#64 * word k = word (24 * k) from scaled k, BitVec.add_comm]
  have shift (off : Word) : word k * 24#64 + (arr + off) = arr + word (24 * k) + off := by
    rw [← BitVec.add_assoc, base]
  have start := cell 0 (by decide) (by decide)
  rw [plus_zero] at start
  simp only [engine, BitVec.ofNat_eq_ofNat, ptr', version', base, shift, head0, head1, head2]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), half, start,
    cell 8 (by decide) (by decide), cell 16 (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window last ex
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.ScriptHash
