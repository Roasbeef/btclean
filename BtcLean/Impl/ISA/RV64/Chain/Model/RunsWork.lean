import BtcLean.Impl.ISA.RV64.Chain.BtcdBigToCompact
import BtcLean.Impl.ISA.RV64.Chain.BtcdCalcWork
import BtcLean.Impl.ISA.RV64.Chain.Go.Weaken
import BtcLean.Impl.ISA.RV64.Chain.Model.BigBytes
import BtcLean.Impl.ISA.RV64.Chain.Model.ExistsCall

/-!
  # btcd's encoding and work functions run in the simple program

  Checked claims:
  * `runs_bigToCompact`: BigToCompact returns for each number up to 2^256. So
    its theorem says something.
  * `runs_calcWork`: the same for CalcWork and each encoding.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open Go Wide

/-- An integer up to 2^256 is small. -/
theorem bigBytes_length {a v : Nat} (small : v ≤ 2 ^ 256) :
    (bigBytes a v).length ≤ 0x100000 := by
  have few : Nat.size v ≤ 257 := (Nat.size_le_size small).trans_eq Nat.size_pow
  simp only [bigBytes, List.length_append, sliceBytes, le_length, digits]
  omega

/-- BigToCompact returns in this program. -/
theorem runs_bigToCompact (v : Nat) (small : v ≤ 2 ^ 256) :
    ∃ (G : Program) (r : Nat → Word) (m : Memory) (d : Word) (len cap : Nat),
      Big m (r 10) d len cap v ∧
      Leads G.p G.lib ⟨btcdRV64BigToCompactBase, r, m⟩
        (Returned G ⟨btcdRV64BigToCompactBase, r, m⟩ [(r 2 + 8#64, 8)] (4 * G.fee + 1088)
          fun q _ => bitsOf (q 10) = getCompact v) := by
  obtain ⟨S, r, m, args, call⟩ := exists_call (bigBytes 0x0f001000 v) (bigBytes_length small)
    (fun _ => 0x0f001000#64) (spill := 8) (depth := 120) (calls := 5) (by decide) (by decide)
    (by decide)
  have one : r 10 = 0x0f001000#64 := args 10 (by decide) (by decide) (by decide)
  have big : BigAt simple S 0x0f001000#64 0x0f001020#64 (digits v) (digits v) v :=
    call.holds.big (by decide) small
  have still := call.ready.world.still
  have value := big.value.same (same_still (fun _ _ => rfl) still big.own)
    (same_still (fun _ _ => rfl) still big.inner)
  rw [← one] at big value
  have enough : 4 * simple.fee + 1088 ≤ 5 * simple.fee := by
    have : simple.fee = 0x10000 := rfl
    omega
  have result := leads_bigToCompact simple_runtime simple_bigArithmetic call.jumps call.work
    call.types (((call.ready.input big.inner).input big.own).cheaper enough) call.spill big.shown
    big.words value (Int.natCast_nonneg v) big.few
  rw [Int.toNat_natCast] at result
  exact ⟨simple, r, m, _, _, _, value, result⟩

/-- CalcWork returns in this program. -/
theorem runs_calcWork (bits : UInt32) :
    ∃ (G : Program) (r : Nat → Word) (m : Memory), bitsOf (r 10) = bits ∧
      Leads G.p G.lib ⟨btcdRV64CalcWorkBase, r, m⟩
        (Returned G ⟨btcdRV64CalcWorkBase, r, m⟩ [(r 2 + 8#64, 8)] (8 * G.fee) fun q heap =>
          NewBig G m heap (q 10) (blockProof bits)) := by
  obtain ⟨S, r, m, args, call⟩ := exists_call [] (by decide)
    (fun _ => BitVec.ofNat 64 bits.toNat) (spill := 8) (depth := 128 + 72) (calls := 8) (by decide)
    (by decide) (by decide)
  have one : bitsOf (r 10) = bits := by
    rw [args 10 (by decide) (by decide) (by decide), bitsOf_ofNat]
  refine ⟨simple, r, m, one, ?_⟩
  have := leads_calcWork simple_runtime simple_bigLibrary simple_bigArithmetic call.jumps
    call.work call.types call.globals call.ready
  rwa [one] at this

end BtcLean.Impl.ISA.RV64.Chain.Model
