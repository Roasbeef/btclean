import BtcLean.Impl.ISA.X86.Chain.BtcdPushData

/-!
  # btcd's ScriptBuilder.AddData on x86-64

  The method checks the size of the data and of the script and calls addData. Here the
  script is empty and the data is short.

  Checked claims:
  * `leads_addData`: the script is the length byte and the data.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Fresh BuilderAt Built count_ne_zero)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {d : Word} {n : Nat}
  {bytes : List UInt8} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- AddData gets the builder and a slice. -/
theorem leads_addData (rt : Runtime G) (msg : MessageLibrary G) (types : MerkleTypes S)
    (code : Linked G.p BtcdBlockContextAMD64.image m)
    (length : bytes.length = n) (some : 1 ≤ n) (few : n ≤ 5)
    (plain : n = 1 → ∀ x ∈ bytes, 16 < x.toNat ∧ x.toNat ≠ 129)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0, 40), (d, 5)] [(r 3, n)] (G.deep + 112 + 88)
      (G.fee + 24))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (cells : Owned (reads G.p) (writes G.p) 8 (r 0, 40))
    (array : Owned (reads G.p) (writes G.p) 1 (d, 5)) (size : r 1 = BitVec.ofNat 64 n)
    (shown : Shown (reads G.p) 1 (r 3, n)) (value : Symbolic.Bytes m (r 3) bytes)
    (at_ : BuilderAt m (r 0) d 0 5) :
    Leads G.p G.lib ⟨btcdAMD64AddDataBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64AddDataBase, r, f, m, fs⟩
        [(r 4 + 8#64, 16), (r 0, 40), (d, 5)] (G.fee + 24) fun q heap => q 0 = r 0 ∧
          ∃ d', Built G.base m heap (r 0) (d, 5) d' (n + 1) (UInt8.ofNat n :: bytes)) := by
  obtain ⟨data, len, cap, fine⟩ := at_
  xgo_start 80
  xgo_run
  rw [ite_eq_right (count_ne_zero (by omega) some)]
  xgo_run
  refine leads_shared 0x797796#64 (fun u heap => Midway G 80 r m u heap ∧ u 0 = r 0 ∧ u 3 = r 3 ∧
    u 1 = BitVec.ofNat 64 n) (fun u g ⟨mid, at0, at3, at1⟩ => ?_) fun finish => ?_
  · have small : (BitVec.ofNat 64 n).toInt = n := by
      rw [BitVec.toInt_eq_toNat_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
    obtain ⟨top_now, base_now, thread_now, low_now, high_now, forward_now, back, saved⟩ := mid
    simp only [subLiteral] at top_now base_now saved
    xgo_run
    rw [ite_eq_right (by omega)]
    xgo_run
    have total : (BitVec.ofNat 64 n + 1#64).toInt = n + 1 := by
      rw [← BitVec.ofNat_add, BitVec.toInt_eq_toNat_of_lt] <;>
        simp only [BitVec.toNat_ofNat] <;> omega
    rw [total, ite_eq_right (by omega)]
    xgo_run
    rw [small, ite_eq_left (by omega)]
    xgo_run
    rename' now => entry
    have now := entry
    xgo_call (leads_pushData (d := d) rt msg types code length some few plain) with q heap
      ⟨same, d', built⟩
    · exact Symbolic.Bytes.same value length (by region)
    · exact ⟨by simp only [readMemory], by simp only [readMemory], by simp only [readMemory],
        by simp only [readMemory]⟩
    xgo_run
    xgo_return
    exact ⟨by xtx_fact, d', Built.start entry (by region) built⟩
  have one : BitVec.ofNat 64 n = 1#64 ↔ n = 1 := by
    rw [← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat]
    omega
  by_cases alone : BitVec.ofNat 64 n = 1#64
  · rw [ite_eq_left alone]
    obtain rfl := one.mp alone
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp length
    obtain ⟨high, other⟩ := plain rfl x (.head _)
    have first := value 0 (Nat.zero_lt_one)
    rw [BitVec.add_zero] at first
    have low : readLE m (r 3) 1 = BitVec.ofNat 64 x.toNat := by
      rw [Btcd.RiscV.readByte, first]
      apply BitVec.eq_of_toNat_eq
      simp
    have lt := x.toNat_lt
    have narrow : BitVec.setWidth 8 (BitVec.ofNat 64 x.toNat) = BitVec.ofNat 8 x.toNat :=
      BitVec.setWidth_ofNat_of_le (by decide) _
    have byte : (BitVec.ofNat 8 x.toNat).toNat = x.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
    xgo_run
    rw [narrow, byte, ite_eq_left high]
    xgo_run
    rw [narrow, ite_eq_right fun same => by
      have := congrArg BitVec.toNat same
      rw [byte] at this
      exact other this]
    exact finish _ _ ⟨by xgo_midway, by xtx_fact, by xtx_fact, by xtx_fact⟩
  · rw [ite_eq_right alone]
    exact finish _ _ ⟨by xgo_midway, by xtx_fact, by xtx_fact, by xtx_fact⟩

end BtcLean.Impl.ISA.X86.Chain
