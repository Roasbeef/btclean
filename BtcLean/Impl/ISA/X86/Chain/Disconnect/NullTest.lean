import BtcLean.Impl.ISA.BlockImages.CoreDisconnectAMD64
import BtcLean.Impl.ISA.X86.Chain.IsCoinBase

/-!
# The coinbase test in `DisconnectBlock`

For a transaction with one input, `DisconnectBlock` asks whether the input spends the null
outpoint. The compiler has put the test into the function.

Checked claims:

* `leads_nullTest`: R15 tells whether the input at RCX spends the null outpoint.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (NullPoint ZeroHash)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs b : Word} {m : Memory} {u : Nat → Word}
  {f : Flags} {post : State → Prop}

/-- The test has ended: R15 holds the answer. -/
private abbrev Answered (p : Permissions) (lib : Library) (fs : Word) (m : Memory)
    (u : Nat → Word) (value : Word) (post : State → Prop) : Prop :=
  ∀ v g, Keeps [1, 3, 4, 5, 12, 13, 14] v u → Forward v → v 15 = value →
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 349#64, v, g, m, fs⟩ post

open Classical in
set_option maxRecDepth 65536 in
/-- The rounds of the loop over the hash from the word `i` on. -/
private theorem leads_hashWords (code : Linked p CoreDisconnectAMD64.image m)
    (shown : Shown (reads p) 8 (b, 104)) {i k : Nat} (count : i + k = 7) {v : Nat → Word}
    {g : Flags} (kept : Keeps [1, 3, 4, 5, 12, 13, 14] v u) (df : Forward v) (u1 : v 1 = b)
    (u2 : v 2 = b + 32#64) (u15 : v 15 = 0#64) (u0 : v 0 = b + BitVec.ofNat 64 (4 * i))
    (zeros : ∀ j < 4 * i, readLE m (b + BitVec.ofNat 64 j) 1 = 0#64)
    (done : Answered p lib fs m u (if NullPoint m b then 1#64 else 0#64) post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 1303#64, v, g, m, fs⟩ post := by
  have at_ (j : Nat) : b + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      b + BitVec.ofNat 64 (4 * i + j) := by rw [← BitVec.ofNat_add]
  have code' := code .disconnectBlock
  have no (n : Nat) (small : n < 32) (other : readLE m (b + BitVec.ofNat 64 n) 1 ≠ 0#64) :
      (if NullPoint m b then 1#64 else 0#64 : Word) = 0#64 :=
    ite_eq_right fun null => other (null.1 n small)
  have differ (n : Nat) (small : 4 * i + n < 32) :
      b + 32#64 ≠ b + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 n) := fun eq => by
    have number := add_left_cancel eq
    rw [← BitVec.ofNat_add] at number
    have value := congrArg BitVec.toNat number
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at value
    omega
  have keeps (x y : Word) : Keeps [1, 3, 4, 5, 12, 13, 14] (put (put v 15 x) 0 y) u := by
    intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact kept _ (by decide)
  x_run code' 1303
  simp only [byte_zero]
  refine leads_branch (fun zero => ?_) fun other => ?_
  · x_run code' 1303
    simp only [byte_zero]
    refine leads_branch (fun one => ?_) fun other => ?_
    · x_run code' 1303
      simp only [byte_zero]
      refine leads_branch (fun two => ?_) fun other => ?_
      · x_run code' 1303
        simp only [byte_zero]
        refine leads_branch (fun three => ?_) fun other => ?_
        · have zeros : ∀ j < 4 * i + 4, readLE m (b + BitVec.ofNat 64 j) 1 = 0#64 := by
            intro j lt
            have : j < 4 * i ∨ j = 4 * i ∨ j = 4 * i + 1 ∨ j = 4 * i + 2 ∨ j = 4 * i + 3 := by omega
            rcases this with low | rfl | rfl | rfl | rfl
            · exact zeros j low
            · exact zero
            · rwa [← at_]
            · rwa [← at_]
            · rwa [← at_]
          have one : u 1 = b := (kept 1 (by decide)).symm.trans u1
          x_run code' 1303
          try simp only [one]
          by_cases last : i = 7
          · subst last
            have at32 : b + 32#64 = b + (BitVec.ofNat 64 (4 * 7) + 4#64) := rfl
            rw [ite_eq_left at32]
            have word : Shown (reads p) 4 (b + 32#64, 4) := by
              have slice := shown.2.field 32 4 (by omega)
              exact ⟨by have := shown.1; dsimp only at this ⊢; bv_omega, slice⟩
            x_run code' 349
            try simp only [one]
            have answer : BitVec.setWidth 64 (if BitVec.setWidth 32 (readLE m (b + 32#64) 4) =
                4294967295#32 then 1#8 else 0#8) = if NullPoint m b then 1#64 else 0#64 := by
              simp only [ones_four, NullPoint, and_iff_right (show ZeroHash m b from zeros)]
              split <;> rfl
            refine done _ _ (fun j mem => ?_) df answer
            simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
            rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact kept _ (by decide)
          · rw [ite_eq_right fun eq => last (by
              have number := add_left_cancel eq
              rw [← BitVec.ofNat_add] at number
              have value := congrArg BitVec.toNat number
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)] at value
              omega)]
            have next : BitVec.ofNat 64 (4 * i) + 4#64 = BitVec.ofNat 64 (4 * (i + 1)) := by
              rw [Nat.mul_succ, BitVec.ofNat_add]
            refine leads_hashWords (i := i + 1) (k := k - 1) code shown (by omega) ?_ ?_ ?_ ?_ ?_
              ?_ zeros done
            · intro j mem
              simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
              rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact kept _ (by decide)
            · exact df
            · exact u1
            · exact u2
            · exact u15
            · exact congrArg (b + ·) next
        · x_run code' 349
          rw [ite_eq_right (differ 3 (by omega))]
          exact done _ _ (keeps _ _) df (no (4 * i + 3) (by omega) (by rwa [← at_])).symm
      · x_run code' 349
        rw [ite_eq_right (differ 2 (by omega))]
        exact done _ _ (keeps _ _) df (no (4 * i + 2) (by omega) (by rwa [← at_])).symm
    · x_run code' 349
      rw [ite_eq_right (differ 1 (by omega))]
      exact done _ _ (keeps _ _) df (no (4 * i + 1) (by omega) (by rwa [← at_])).symm
  · x_run code' 349
    have first : b + 32#64 ≠ b + BitVec.ofNat 64 (4 * i) := by
      have plain := differ 0 (by omega)
      rwa [show BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 0 = BitVec.ofNat 64 (4 * i) from
        BitVec.add_zero _] at plain
    rw [ite_eq_right first]
    refine done _ _ (fun j mem => ?_) df (no (4 * i) (by omega) other).symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact kept _ (by decide)
termination_by k

open Classical in
set_option maxRecDepth 65536 in
/-- R15 is one exactly if the input whose record starts at RCX spends the null outpoint. -/
theorem leads_nullTest (code : Linked p CoreDisconnectAMD64.image m)
    (shown : Shown (reads p) 8 (b, 104)) (df : Forward u) (u1 : u 1 = b) (u15 : u 15 = 0#64)
    (done : ∀ v g, Keeps [1, 3, 4, 5, 12, 13, 14] v u → Forward v →
      v 15 = (if NullPoint m b then 1#64 else 0#64) →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 349#64, v, g, m, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 1248#64, u, f, m, fs⟩ post := by
  have code' := code .disconnectBlock
  x_run code' 1303
  refine leads_hashWords (i := 0) (k := 7) (u := u) code shown rfl ?_ ?_ ?_ ?_ ?_ ?_
    (fun j no => absurd no (Nat.not_lt_zero j)) done
  · intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain
