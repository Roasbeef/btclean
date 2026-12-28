import BtcLean.Impl.ISA.BlockImages.CoreDisconnectAMD64
import BtcLean.Impl.ISA.X86.Chain.Disconnect.OutState

/-!
# The next output

Checked claims:

* `leads_nextOutput`: after an output, the loop goes to the next one, or it ends.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Spells)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word}
  {r u : Nat → Word} {f : Flags} {t ob w16 w24 : Word} {cb : Bool} {o n : Nat}
  {hash : List UInt8} {heap : Memory} {post : State → Prop}

/-- The number of outputs, as the code divides the length of their vector by 40. -/
theorem forty_count {n : Nat} (room : 40 * n < 2 ^ 63) :
    (BitVec.ofNat 64 (40 * n)).sshiftRight 3 * 14757395258967641293#64 = BitVec.ofNat 64 n := by
  have positive : (BitVec.ofNat 64 (40 * n)).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have shifted : (BitVec.ofNat 64 (40 * n)).sshiftRight 3 = BitVec.ofNat 64 (5 * n) := by
    rw [BitVec.sshiftRight_eq_of_msb_false positive]
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    omega
  have one : BitVec.ofNat 64 5 * 14757395258967641293#64 = 1#64 := by decide
  rw [shifted, BitVec.ofNat_mul, BitVec.mul_comm (BitVec.ofNat 64 5), BitVec.mul_assoc, one,
    BitVec.mul_one]

set_option maxRecDepth 65536 in
/-- After the output `o` the loop goes to the output `o + 1`, or it ends. -/
theorem leads_nextOutput (code : Linked p CoreDisconnectAMD64.image heap)
    (stack : Owned (reads p) (writes p) 16 (disconnectStack r))
    (state : OutState r t cb o w16 w24 hash u heap) (u2 : u 2 = ob)
    (header : Shown (reads p) 8 (t + 24#64, 24))
    (finish : readLE heap (t + 32#64) 8 = ob + BitVec.ofNat 64 (40 * n))
    (room : 40 * n < 2 ^ 63) (small : o < n) (short : hash.length ≤ 32)
    (more : o + 1 < n → ∀ v g mid, OutState r t cb (o + 1) w16 w24 hash v mid → v 2 = ob →
      v 3 = u 3 → Changes [(r 4 - 400#64, 8)] heap mid →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 448#64, v, g, mid, fs⟩ post)
    (last : o + 1 = n → ∀ v g mid, OutState r t cb (o + 1) w16 w24 hash v mid →
      Changes [(r 4 - 400#64, 8)] heap mid →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 664#64, v, g, mid, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 408#64, u, f, heap, fs⟩ post := by
  have code' := code .disconnectBlock
  have df := state.df
  have u4 := state.u4
  have u5 := state.u5
  have u12 := state.u12
  have u14 := state.u14
  have slot := state.slot
  unfold disconnectStack at stack
  x_run code'
  have length : ob + BitVec.ofNat 64 (40 * n) - ob = BitVec.ofNat 64 (40 * n) := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have next : BitVec.ofNat 64 o + 1#64 = BitVec.ofNat 64 (o + 1) := by
    rw [BitVec.ofNat_add]
  have count : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have index : (BitVec.ofNat 64 (o + 1)).toNat = o + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [length, forty_count room, next, count, index]
  have changes : Changes [(r 4 - 400#64, 8)] heap
      (Btcd.RiscV.storeLE 8 heap (r 4 + 18446744073709551216#64) (BitVec.ofNat 64 (o + 1))) := by
    region
  have copy (a : Word) (k : Nat) (gap : Apart (r 4 - 400#64, 8) (a, k)) :
      Copy heap (Btcd.RiscV.storeLE 8 heap (r 4 + 18446744073709551216#64)
        (BitVec.ofNat 64 (o + 1))) a a k :=
    copy_of_changes changes gap
  refine leads_branch (fun stop => ?_) fun go => ?_
  · refine last (by omega) _ _ _ ?_ changes
    refine ⟨by x_fact, by x_fact, by x_fact, ?_, by x_fact, ?_, by x_fact, by x_fact, ?_, ?_,
      fun i lt => ?_⟩
    · x_fact
      exact state.u13
    · x_fact
      exact state.u15
    · exact (read_copied (copy _ 8 (by region))).trans state.outer
    · exact (read_copied (copy _ 8 (by region))).trans state.row
    · rw [copy (r 4 - 232#64) 32 (by region) i (by omega)]
      exact state.hash i lt
  · refine more (by omega) _ _ _ ?_ ?_ ?_ changes
    · refine ⟨by x_fact, by x_fact, by x_fact, ?_, by x_fact, ?_, by x_fact, by x_fact, ?_, ?_,
        fun i lt => ?_⟩
      · x_fact
        exact state.u13
      · x_fact
        exact state.u15
      · exact (read_copied (copy _ 8 (by region))).trans state.outer
      · exact (read_copied (copy _ 8 (by region))).trans state.row
      · rw [copy (r 4 - 232#64) 32 (by region) i (by omega)]
        exact state.hash i lt
    · x_fact
    · x_fact

end BtcLean.Impl.ISA.X86.Chain
