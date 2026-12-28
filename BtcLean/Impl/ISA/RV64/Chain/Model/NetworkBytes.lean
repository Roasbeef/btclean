import BtcLean.Impl.ISA.RV64.Chain.Go.NetworkAt
import BtcLean.Impl.ISA.RV64.Chain.Go.VersionsAt
import BtcLean.Impl.ISA.RV64.Chain.Model.BigBytes

/-!
  # Any network in memory

  The bytes of a BlockChain with the parameters of a network. The parameters
  follow it, and the proof of work limit comes last. Fields that the header
  checks do not read are zero.

  Checked claims:
  * `Holds.params` and `Holds.versions`: the bytes of the parameters satisfy
    `ParamsAt` and `VersionsAt`.
  * `Holds.object`: a BlockChain that points to parameters satisfies
    `NetworkAt`.
  * `Holds.network`: the same if the parameters follow it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open Go Wide

/-- The heights of the version rule. The other fields are zero. -/
def versionBytes (v : HeaderVersionParams) : List (BitVec 8) :=
  le 2 0 ++ (le 4 v.bip34Height ++ (le 12 0 ++ (le 4 v.bip65Height ++ (le 4 v.bip66Height ++
    le 8 0))))

/-- Their size. -/
theorem versionBytes_length (v : HeaderVersionParams) : (versionBytes v).length = 34 := by
  simp [versionBytes]

/-- The parameters of a network at `a`. -/
def paramsBytes (a : Nat) (p : PowParams) (v : HeaderVersionParams) : List (BitVec 8) :=
  le 104 0 ++ (le 8 (a + 192) ++ (le 4 p.powLimitCompact.toNat ++ (le 1 p.noRetargeting.toNat ++
    (le 1 p.enforceBip94.toNat ++ (versionBytes v ++ (le 8 (p.targetTimespan * 1000000000) ++
      (le 16 0 ++ (le 1 p.allowMinDifficultyBlocks.toNat ++ (le 7 0 ++
        (le 8 (p.targetSpacing * 2 * 1000000000) ++ bigBytes (a + 192) p.powLimit))))))))))

/-- Their size. -/
theorem paramsBytes_length (a : Nat) (p : PowParams) (v : HeaderVersionParams) :
    (paramsBytes a p v).length = 224 + 8 * digits p.powLimit := by
  simp only [paramsBytes, bigBytes, versionBytes_length, List.length_append, le_length,
    sliceBytes_length]
  omega

/-- The first fields of a BlockChain that points to parameters at `c`. -/
def objectBytes (c : Nat) (p : PowParams) : List (BitVec 8) :=
  le 48 0 ++ (le 8 c ++ (le 48 0 ++ (le 8 (p.targetTimespan / 4) ++
    (le 8 (p.targetTimespan * 4) ++ (le 4 p.interval ++ le 4 0)))))

/-- Their size. -/
theorem objectBytes_length (c : Nat) (p : PowParams) : (objectBytes c p).length = 128 := by
  simp [objectBytes]

/-- A BlockChain at `a`. No version rule holds in its network. -/
def networkBytes (a : Nat) (p : PowParams) : List (BitVec 8) :=
  objectBytes (a + 128) p ++ paramsBytes (a + 128) p ⟨0, 0, 0⟩

/-- Its size. -/
theorem networkBytes_length (a : Nat) (p : PowParams) :
    (networkBytes a p).length = 352 + 8 * digits p.powLimit := by
  rw [networkBytes, List.length_append, objectBytes_length, paramsBytes_length]
  omega

variable {S : Given} {a c : Nat} {p : PowParams} {v : HeaderVersionParams}
  {serve : Word → Btcd.RiscV.State → Btcd.RiscV.State}

private theorem Holds.flag {b : Bool} (h : Holds S a (le 1 b.toNat)) :
    readLE S.start (BitVec.ofNat 64 a) 1 = flagWord b := by
  rw [h.number (by decide) (by cases b <;> decide)]
  cases b <;> rfl

/-- The bytes give the parameters. -/
theorem Holds.params (at_ : Holds S a (paramsBytes a p v)) (even : a % 8 = 0)
    (limit : p.powLimit ≤ 2 ^ 256) (small : p.targetTimespan * 4 < 2 ^ 32)
    (long : 4 ≤ p.targetTimespan) (some : 0 < p.interval) :
    ParamsAt (program serve) S (BitVec.ofNat 64 a) p := by
  have room := at_.1
  have size := paramsBytes_length a p v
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
  simp only [le_length, versionBytes_length, Nat.add_assoc, Nat.reduceAdd]
    at h1 h2 h3 h4 h5 h6 h7 h8
  have fields := h1
  have big := h8.big (serve := serve) (by omega) limit
  have link := h1.left.number (by decide) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, small, long⟩
  all_goals rw [← BitVec.ofNat_add]
  · refine fields.shown (by omega) ?_
    simp only [List.length_append, le_length, versionBytes_length]
    omega
  · refine fields.within ?_
    simp only [List.length_append, le_length, versionBytes_length]
    omega
  · rw [link]
    exact ⟨_, _, _, big⟩
  · exact h2.left.number (by decide) p.powLimitCompact.toNat_lt
  · exact h3.left.flag
  · exact h4.left.flag
  · exact h5.left.number (by decide) (by omega)
  · exact h6.left.flag
  · exact h7.left.number (by decide) (by omega)

/-- The bytes give the heights of the version rule. -/
theorem Holds.versions (at_ : Holds S a (paramsBytes a p v))
    (small : v.bip34Height < 2 ^ 31 ∧ v.bip66Height < 2 ^ 31 ∧ v.bip65Height < 2 ^ 31) :
    VersionsAt S (BitVec.ofNat 64 a) v := by
  have h1 := at_.right.right.right.right.right.left.right
  have h2 := h1.right.right
  have h3 := h2.right
  simp only [le_length, Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3
  refine ⟨?_, ?_, ?_, small⟩
  all_goals rw [← BitVec.ofNat_add]
  · exact h1.left.number (by decide) (by omega)
  · exact h3.left.number (by decide) (by omega)
  · exact h2.left.number (by decide) (by omega)

/-- A BlockChain that points to the parameters of the network. -/
theorem Holds.object (at_ : Holds S a (objectBytes c p)) (even : a % 8 = 0) (bound : c < 2 ^ 63)
    (small : p.targetTimespan * 4 < 2 ^ 32) (some : 0 < p.interval)
    (params : ParamsAt (program serve) S (BitVec.ofNat 64 c) p) :
    NetworkAt (program serve) S (BitVec.ofNat 64 a) p := by
  have few : p.interval ≤ p.targetTimespan := Nat.div_le_self ..
  have h1 := at_.right
  have h2 := h1.right.right
  have h3 := h2.right
  have h4 := h3.right
  simp only [le_length, Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4
  have link := h1.left.number (by decide) (by omega)
  refine ⟨at_.shown even (objectBytes_length c p).ge, ?_, ?_, ?_, ?_, ?_, ?_, some, by omega⟩
  all_goals rw [← BitVec.ofNat_add]
  · exact h1.within (by simp only [List.length_append, le_length]; omega)
  · exact h2.within (by simp only [List.length_append, le_length]; omega)
  · rw [link]
    exact params
  · exact h2.left.number (by decide) (by omega)
  · exact h3.left.number (by decide) (by omega)
  · exact h4.left.number (by decide) (by omega)

/-- The bytes give a BlockChain of the network. -/
theorem Holds.network (at_ : Holds S a (networkBytes a p)) (even : a % 8 = 0)
    (limit : p.powLimit ≤ 2 ^ 256) (small : p.targetTimespan * 4 < 2 ^ 32)
    (long : 4 ≤ p.targetTimespan) (some : 0 < p.interval) :
    NetworkAt (program serve) S (BitVec.ofNat 64 a) p := by
  have right := at_.right
  rw [objectBytes_length] at right
  have room := right.1
  exact at_.left.object even (by omega) small some
    (right.params (by omega) limit small long some)

end BtcLean.Impl.ISA.RV64.Chain.Model
