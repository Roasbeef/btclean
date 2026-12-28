import BtcLean.Impl.ISA.RV64.Chain.BtcdPushData
import BtcLean.Impl.ISA.RV64.Chain.Go.Shared

/-!
  # btcd's ScriptBuilder.AddData on RV64

  The method checks the size of the data and calls addData. Here the script is empty,
  the data has at most five bytes, and no opcode has the data as its number.

  Checked claims:
  * `leads_addData`: the script is the length byte and the data.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {d : Word} {n : Nat}
  {bytes : List UInt8}

set_option maxRecDepth 65536 in
/-- AddData gets the builder and a slice. -/
theorem leads_addData (rt : Runtime G) (msg : MessageLibrary G) (types : MerkleTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdBlockContextRV64.image m)
    (length : bytes.length = n) (some : 1 ≤ n) (few : n ≤ 5)
    (plain : n = 1 → ∀ x ∈ bytes, 16 < x.toNat ∧ x.toNat ≠ 129)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10, 40), (d, 5)] [(r 11, n)] (G.deep + 112 + 80)
      (G.fee + 24))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (cells : Owned G.p.readable G.p.writable 8 (r 10, 40))
    (array : Owned G.p.readable G.p.writable 1 (d, 5)) (size : r 12 = BitVec.ofNat 64 n)
    (shown : Shown G.p.readable 1 (r 11, n)) (value : Symbolic.Bytes m (r 11) bytes)
    (at_ : BuilderAt m (r 10) d 0 5) :
    Leads G.p G.lib ⟨btcdRV64AddDataBase, r, m⟩ (Returned G ⟨btcdRV64AddDataBase, r, m⟩
      [(r 2 + 8#64, 16), (r 10, 40), (d, 5)] (G.fee + 24) fun q heap => q 10 = r 10 ∧
        ∃ d', Built G m heap (r 10) (d, 5) d' (n + 1) (UInt8.ofNat n :: bytes)) := by
  obtain ⟨data, len, cap, fine⟩ := at_
  go_start 80
  go_run
  rw [ite_eq_right (count_ne_zero (by omega) some)]
  go_run
  have one : BitVec.ofNat 64 n + 18446744073709551615#64 = 0#64 ↔ n = 1 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  refine leads_shared 0x2d45ce#64 (fun u => u 2 = r 2 + 18446744073709551536#64 ∧
    u 27 = G.thread ∧ u 10 = r 10 ∧ u 11 = r 11 ∧ u 12 = BitVec.ofNat 64 n) ?_ fun finish => ?_
  · intro u ⟨top, thread', at10, at11, at12⟩
    have small : (BitVec.ofNat 64 n).toInt = n := by
      rw [BitVec.toInt_eq_toNat_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
    go_run
    rw [ite_eq_right (by omega)]
    go_run
    have total : (BitVec.ofNat 64 n + 1#64).toInt = n + 1 := by
      rw [← BitVec.ofNat_add, BitVec.toInt_eq_toNat_of_lt] <;>
        simp only [BitVec.toNat_ofNat] <;> omega
    rw [ite_eq_right (by omega)]
    go_run
    rw [ite_eq_left (by omega)]
    go_run
    rename' now => entry
    have now := entry
    go_call (leads_pushData (d := d) rt msg types jumps code length some few plain) with q heap
      ⟨same, d', built⟩
    · exact Symbolic.Bytes.same value length (by region)
    · exact ⟨by simp only [readMemory], by simp only [readMemory], by simp only [readMemory],
        by simp only [readMemory]⟩
    go_run
    go_return
    exact ⟨trivial, d', Built.start entry (by region) built⟩
  refine leads_branch (fun alone => ?_) fun many => ?_
  · obtain rfl := one.mp alone
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp length
    obtain ⟨high, other⟩ := plain rfl x (.head _)
    have first := value 0 (Nat.zero_lt_one)
    rw [BitVec.add_zero] at first
    have low : readLE m (r 11) 1 = BitVec.ofNat 64 x.toNat := by
      rw [Btcd.RiscV.readByte, first]
      apply BitVec.eq_of_toNat_eq
      simp
    have lt := x.toNat_lt
    have over : 16 < (BitVec.ofNat 64 x.toNat).toNat := by
      rw [BitVec.toNat_ofNat]
      omega
    have differ : ¬BitVec.ofNat 64 x.toNat = 129#64 := fun eq => other (by
      have := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat] at this
      omega)
    go_run
    rw [ite_eq_left over]
    go_run
    rw [ite_eq_right differ]
    exact finish _ (by simp only [↓readPut, and_self])
  · exact finish _ (by simp only [↓readPut, and_self])

end BtcLean.Impl.ISA.RV64.Chain
