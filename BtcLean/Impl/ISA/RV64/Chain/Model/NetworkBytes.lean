import BtcLean.Impl.ISA.RV64.Chain.Go.NetworkAt
import BtcLean.Impl.ISA.RV64.Chain.Model.BigBytes

/-!
  # Any network in memory

  The bytes of a BlockChain with the parameters of a network. The parameters
  follow it, and the proof of work limit comes last. Fields that the header
  checks do not read are zero.

  Checked claims:
  * `Holds.network`: these bytes satisfy `NetworkAt`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open Go Wide

/-- The parameters of a network at `a`. -/
def paramsBytes (a : Nat) (p : PowParams) : List (BitVec 8) :=
  le 80 0 ++ (le 8 (a + 168) ++ (le 4 p.powLimitCompact.toNat ++ (le 1 p.noRetargeting.toNat ++
    (le 1 p.enforceBip94.toNat ++ (le 34 0 ++ (le 8 (p.targetTimespan * 1000000000) ++
      (le 16 0 ++ (le 1 p.allowMinDifficultyBlocks.toNat ++ (le 7 0 ++
        (le 8 (p.targetSpacing * 2 * 1000000000) ++ bigBytes (a + 168) p.powLimit))))))))))

/-- A BlockChain at `a`. -/
def networkBytes (a : Nat) (p : PowParams) : List (BitVec 8) :=
  le 48 0 ++ (le 8 (a + 128) ++ (le 48 0 ++ (le 8 (p.targetTimespan / 4) ++
    (le 8 (p.targetTimespan * 4) ++ (le 4 p.interval ++ (le 4 0 ++ paramsBytes (a + 128) p))))))

/-- Its size. -/
theorem networkBytes_length (a : Nat) (p : PowParams) :
    (networkBytes a p).length = 328 + 8 * digits p.powLimit := by
  simp only [networkBytes, paramsBytes, bigBytes, List.length_append, le_length,
    sliceBytes_length]
  omega

variable {S : Given} {a : Nat} {p : PowParams}
  {serve : Word → Btcd.RiscV.State → Btcd.RiscV.State}

private theorem Holds.flag {b : Bool} (h : Holds S a (le 1 b.toNat)) :
    readLE S.start (BitVec.ofNat 64 a) 1 = flagWord b := by
  rw [h.number (by decide) (by cases b <;> decide)]
  cases b <;> rfl

/-- The bytes give the parameters. -/
theorem Holds.params (at_ : Holds S a (paramsBytes a p)) (even : a % 8 = 0)
    (limit : p.powLimit ≤ 2 ^ 256) (small : p.targetTimespan * 4 < 2 ^ 32)
    (long : 4 ≤ p.targetTimespan) (some : 0 < p.interval) :
    ParamsAt (program serve) S (BitVec.ofNat 64 a) p := by
  have room := at_.1
  have size : (paramsBytes a p).length = 200 + 8 * digits p.powLimit := by
    simp only [paramsBytes, bigBytes, List.length_append, le_length, sliceBytes_length]
    omega
  have spacing : p.targetSpacing ≤ p.targetTimespan := by
    have := Nat.div_mul_le_self p.targetTimespan p.targetSpacing
    have := Nat.le_mul_of_pos_left p.targetSpacing some
    rw [PowParams.interval] at this
    omega
  have h1 := at_.right
  have h2 := h1.right
  have h3 := h2.right
  have h4 := h3.right
  have h5 := h4.right.right
  have h6 := h5.right.right
  have h7 := h6.right.right
  have h8 := h7.right
  simp only [le_length, Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 h8
  have fields := h1
  have big := h8.big (serve := serve) (by omega) limit
  have link := h1.left.number (by decide) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, small, long⟩
  all_goals rw [← BitVec.ofNat_add]
  · refine fields.shown (by omega) ?_
    simp only [List.length_append, le_length]
    omega
  · refine fields.within ?_
    simp only [List.length_append, le_length]
    omega
  · rw [link]
    exact ⟨_, _, _, big⟩
  · exact h2.left.number (by decide) p.powLimitCompact.toNat_lt
  · exact h3.left.flag
  · exact h4.left.flag
  · exact h5.left.number (by decide) (by omega)
  · exact h6.left.flag
  · exact h7.left.number (by decide) (by omega)

/-- The bytes give a BlockChain of the network. -/
theorem Holds.network (at_ : Holds S a (networkBytes a p)) (even : a % 8 = 0)
    (limit : p.powLimit ≤ 2 ^ 256) (small : p.targetTimespan * 4 < 2 ^ 32)
    (long : 4 ≤ p.targetTimespan) (some : 0 < p.interval) :
    NetworkAt (program serve) S (BitVec.ofNat 64 a) p := by
  have room := at_.1
  rw [networkBytes_length] at room
  have few : p.interval ≤ p.targetTimespan := Nat.div_le_self ..
  have h1 := at_.right
  have h2 := h1.right.right
  have h3 := h2.right
  have h4 := h3.right
  have h5 := h4.right.right
  simp only [le_length, Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 h5
  have link := h1.left.number (by decide) (by omega)
  refine ⟨at_.shown even ?_, ?_, ?_, ?_, ?_, ?_, ?_, some, by omega⟩
  · rw [networkBytes_length]
    omega
  all_goals rw [← BitVec.ofNat_add]
  · exact h1.within (by simp only [List.length_append, le_length]; omega)
  · exact h2.within (by simp only [List.length_append, le_length]; omega)
  · rw [link]
    exact h5.params (by omega) limit small long some
  · exact h2.left.number (by decide) (by omega)
  · exact h3.left.number (by decide) (by omega)
  · exact h4.left.number (by decide) (by omega)

end BtcLean.Impl.ISA.RV64.Chain.Model
