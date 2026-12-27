import BtcLean.Impl.ISA.RV64.Chain.Coins.NullScan
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyParts
import BtcLean.Impl.ISA.RV64.Chain.Connect.Entry
import BtcLean.Impl.ISA.RV64.Chain.Connect.ManagerAt
import BtcLean.Impl.ISA.RV64.Chain.NameRegs

/-!
# The assumed valid block in `ConnectBlock`

The user can name a block whose ancestors are assumed to have valid scripts. The proof covers a node
without this option. Then the function decides to check the scripts.

Checked claims:

* `connectAssumed`: the hash of the assumed valid block is null, so the function goes on without the
  tests that can turn the script checks off.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {r u w : Nat → Word} {b n c : Word} {i : Nat}
  {heap : Memory}

/-- The registers that the search keeps. -/
abbrev assumedKept : List Nat := [2, 3, 4, 8, 9, 12, 13, 21, 22, 24, 26]

set_option maxRecDepth 65536 in
/-- A round of the search looks at four bytes. -/
private theorem assumedScan (code : Linked p CoreConnectRV64.image heap)
    (shown : Shown p.readable 1 (b, 33)) (zeros : Zeros heap b 32) (lt : i < 8)
    (w13 : w 13 = b + 32#64) (w15 : w 15 = b + BitVec.ofNat 64 (4 * i)) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 788#64, w, heap⟩
      (ScanRound (coreRV64ConnectBlockBase + 788#64) (fun _ => False)
        (coreRV64ConnectBlockBase + 6338#64) b 15 assumedKept i w heap) := by
  have zero (j : Nat) (small : j < 4) :
      readLE heap (b + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) 1 = 0#64 := by
    have := zeros (4 * i + j) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp [readLE, this]
  have last : b + 32#64 = b + BitVec.ofNat 64 (4 * i) + 4#64 ↔ i = 7 := by
    rw [BitVec.add_assoc, BitVec.add_right_inj]
    constructor
    · intro eq
      have := congrArg BitVec.toNat eq
      rw [BitVec.toNat_add, toNat_small (by omega)] at this
      simp only [BitVec.toNat_ofNat] at this
      omega
    · rintro rfl
      rfl
  have next : b + BitVec.ofNat 64 (4 * i) + 4#64 = b + BitVec.ofNat 64 (4 * (i + 1)) := by
    rw [BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
  have bytes : Shown p.readable 1 (b + BitVec.ofNat 64 (4 * i), 4) := shown_slice shown (by omega)
  have finish {q : Nat → Word} {pc : Word} (kept : Keeps assumedKept q w)
      (q15 : q 15 = b + BitVec.ofNat 64 (4 * i) + 4#64)
      (at_ : pc = if i = 7 then coreRV64ConnectBlockBase + 6338#64 else
        coreRV64ConnectBlockBase + 788#64) :
      ScanRound (coreRV64ConnectBlockBase + 788#64) (fun _ => False)
        (coreRV64ConnectBlockBase + 6338#64) b 15 assumedKept i w heap ⟨pc, q, heap⟩ :=
    ⟨rfl, kept, .inr ⟨fun j small => by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact zero j small, q15.trans next, at_⟩⟩
  have z0 := zero 0 (by decide)
  have z1 := zero 1 (by decide)
  have z2 := zero 2 (by decide)
  have z3 := zero 3 (by decide)
  rw [BitVec.add_zero] at z0
  generalize b + BitVec.ofNat 64 (4 * i) = c at *
  clear zero zeros next
  have code' := connectBests_loaded (code .connectBlock)
  rv_run code' 380
  rv_run code'
  rv_run code'
  rv_run code'
  rv_run code' 380
  refine leads_branch (fun done => ?_) fun more => ?_
  · rv_run code'
    exact .done (finish (by rv_keeps) (by rv_fact) (ite_eq_left (last.1 done)).symm)
  · refine .done (finish (by rv_keeps) (by rv_fact) ?_)
    exact (ite_eq_right fun eq => more (last.2 eq)).symm

set_option maxRecDepth 65536 in
/-- The user has not named an assumed valid block. -/
theorem connectAssumed (code : Linked p CoreConnectRV64.image heap)
    (node : ManagerAt p n c heap) (u8 : u 8 = n) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 702#64, u, heap⟩ fun t =>
      t.pc = coreRV64ConnectBlockBase + 802#64 ∧ t.mem = heap ∧
        Keeps [2, 3, 4, 8, 9, 21, 22, 24, 26] t.regs u := by
  obtain ⟨shown, -⟩ := node.assumed
  have set := node.set
  have code' := connectBests_loaded (code .connectBlock)
  rv_run code'
  rv_run code' 316
  refine leads_known (known := fun q => q 8 = n ∧ q 12 = n + 1960#64 ∧ q 13 = 32#64 ∧
    q 15 = n + 1928#64 ∧ Keeps [2, 3, 4, 8, 9, 21, 22, 24, 26] q u) ?_ ?_
  · refine ⟨by rv_fact, by rv_fact, ?_, by rv_fact, by clear u8; rv_keeps⟩
    exact (by bv_omega : n + 1960#64 - (n + 1928#64) = 32#64)
  rintro q ⟨q8, q12, q13, q15, kept⟩
  rv_run code' 380
  rv_run code' 380
  refine name_regs fun w regs' => ?_
  have w8 : w 8 = n := by subst regs'; rv_fact
  have w12 : w 12 = n + 1928#64 + 32#64 := by subst regs'; rv_fact
  have w13 : w 13 = n + 1928#64 + 32#64 := by
    subst regs'
    change n + _ = _
    rw [BitVec.add_assoc]
    rfl
  have w15 : w 15 = n + 1928#64 := by subst regs'; rv_fact
  replace kept : Keeps [2, 3, 4, 8, 9, 21, 22, 24, 26] w u := by
    subst regs'
    clear q8
    rv_keeps
  clear regs'
  refine (leads_nullEnd (b := n + 1928#64) (cur := 15) (kept := assumedKept)
    (fun i lt q same at_ => assumedScan code shown node.none lt
      ((same 13 (by decide)).trans w13) at_) w15).bind ?_
  rintro ⟨pc, q, out⟩ ⟨rfl, same, ⟨no, -⟩ | ⟨at_, end_, -⟩⟩
  · exact no.elim
  dsimp only at at_ end_ same
  subst at_
  have z12 : q 12 = n + 1928#64 + 32#64 := (same 12 (by decide)).trans w12
  replace kept : Keeps [2, 3, 4, 8, 9, 21, 22, 24, 26] q u := fun k mem =>
    (same k (by revert k; decide)).trans (kept k mem)
  have code' := connectNulls_loaded (code .connectBlock)
  rv_run code' 4
  refine leads_known (known := fun w => w 14 = 0#64 ∧ Keeps [2, 3, 4, 8, 9, 21, 22, 24, 26] w u)
    ⟨BitVec.sub_self _, by clear z12 end_ same; rv_keeps⟩ ?_
  rintro w ⟨w14, kept⟩
  refine Leads.mono (post := fun t => t.pc = coreRV64ConnectBlockBase + 802#64 ∧ t.mem = out ∧
    Keeps [2, 3, 4, 8, 9, 21, 22, 24, 26] t.regs w) ?_ fun t done =>
      ⟨done.1, done.2.1, fun k mem => (done.2.2 k mem).trans (kept k mem)⟩
  clear kept
  rv_run code'
  rv_run code'
  rv_run code'
  rv_run code'
  exact .done ⟨rfl, rfl, by dsimp only; rv_keeps⟩

end BtcLean.Impl.ISA.RV64.Chain
