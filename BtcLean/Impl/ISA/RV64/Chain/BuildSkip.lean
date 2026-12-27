import BtcLean.Impl.ISA.RV64.Chain.GetAncestor

/-!
  # The second pointer of a new index entry in Core on RV64

  `BuildSkip` sets the pointer `pskip` of an entry that already has its height
  and the pointer to the previous entry. The pointer makes the search for an
  ancestor fast. An entry without a previous block keeps the pointer.

  Checked claims:
  * `leads_buildSkip`: the pointer leads to the entry at `skipHeight`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {rest : Branch}

set_option maxRecDepth 65536 in
/-- `BuildSkip` sets the second pointer of the entry A0 on top of the branch
`rest`. -/
theorem leads_buildSkip (host : Host p lib cell m) (code : Linked p CoreHeaderRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 80#64, 80))
    (object : Owned p.readable p.writable 8 (r 10, 28))
    (gap : Apart (r 2 - 80#64, 80) (r 10, 28))
    (chain : BranchAt p rest m) (small : rest.length < 2 ^ 31)
    (previous : readLE m (r 10 + 8#64) 8 = rest.tip)
    (height : readLE m (r 10 + 24#64) 4 = BitVec.ofNat 64 rest.length) :
    Leads p lib ⟨coreRV64BuildSkipBase, r, m⟩
      (Returned ⟨coreRV64BuildSkipBase, r, m⟩ [(r 2 - 80#64, 80), (r 10 + 16#64, 8)] fun _ heap =>
        readLE heap (r 10 + 16#64) 8 = if rest = [] then readLE m (r 10 + 16#64) 8 else
          (rest.below (skipHeight rest.length)).tip) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
  have code' := code .buildSkip
  cases rest with
  | nil =>
    rw [Branch.tip] at previous
    rv_run code' 56
    rv_run code' 58
    rv_run code'
    rv_return
    rw [ite_eq_left trivial]
    rv_fact
  | cons e rest =>
    obtain ⟨shown, fixed⟩ := chain.1.links
    have live := host.live (a := e.1) (by region)
    rw [Branch.tip] at previous
    rw [List.length_cons] at height small ⊢
    rw [ite_eq_right (List.cons_ne_nil _ _)]
    have call (u : Nat → Word) (heap : Memory) (host : Host p lib cell heap)
        (code : Linked p CoreHeaderRV64.image heap) (chain : BranchAt p (e :: rest) heap)
        (u2 : u 2 = r 2 - 48#64) (u8 : u 8 = r 10)
        (u9 : u 9 = cell) (u10 : u 10 = e.1)
        (u11 : u 11 = BitVec.ofNat 64 (skipHeight (rest.length + 1)))
        (kept : Keeps [3, 4, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r)
        (s1 : readLE heap (r 2 - 8#64) 8 = r 1) (s8 : readLE heap (r 2 - 16#64) 8 = r 8)
        (s9 : readLE heap (r 2 - 24#64) 8 = r 9)
        (sg : readLE heap (r 2 - 40#64) 8 = readLE m cell 8)
        (changes : Changes [(r 2 - 80#64, 80), (r 10 + 16#64, 8)] m heap) :
        Leads p lib ⟨coreRV64BuildSkipBase + 52#64, u, heap⟩
          (Returned ⟨coreRV64BuildSkipBase, r, m⟩ [(r 2 - 80#64, 80), (r 10 + 16#64, 8)]
            fun _ heap => readLE heap (r 10 + 16#64) 8 =
              (Branch.below (e :: rest) (skipHeight (rest.length + 1))).tip) := by
      have code' := code .buildSkip
      have lower : skipHeight (rest.length + 1) < (e :: rest).length := skipHeight_lt (by omega)
      rv_run code'
      rv_call leads_getAncestor host code (es := e :: rest)
        (tip := Eq.trans (by rv_fact) (show e.1 = Branch.tip (e :: rest) from rfl))
        with q heap' changes' found
      have code' := code .buildSkip
      rv_run code'
      rv_run code'
      rv_return
      rv_fact
    have clip : ((BitVec.ofNat 64 (rest.length + 1)).setWidth 32).signExtend 64 =
        BitVec.ofNat 64 (rest.length + 1) := by
      rw [narrow_ofNat, signed_small small]
    have number : (BitVec.ofNat 64 (rest.length + 1)).toInt = (rest.length + 1 : Nat) :=
      toInt_small (by omega)
    have one := less (a := rest.length + 1) 1 18446744073709551615 rfl (by omega) small
    rv_run code' 56
    refine leads_branch (fun none => absurd none live) fun _ => ?_
    rv_run code' 52
    simp only [clip, number]
    refine leads_branch (fun low => ?_) fun high => ?_
    · refine call _ _ host code chain ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try rv_fact
      rw [skipHeight, ite_eq_left (by omega)]
    · rv_run code' 52 78
      simp only [parity small, one]
      refine leads_branch (fun even => ?_) fun odd => ?_
      · refine call _ _ host code chain ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try rv_fact
        rw [← even_skip even (by omega) small, BitVec.and_comm]
      · have two := less (a := rest.length + 1) 2 18446744073709551614 rfl (by omega) small
        rv_run code' 52
        simp only [two]
        refine call _ _ host code chain ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try rv_fact
        rw [← odd_skip (by omega) (by omega) small,
          BitVec.and_comm (BitVec.ofNat 64 (rest.length + 1 - 2))]

end BtcLean.Impl.ISA.RV64.Chain
