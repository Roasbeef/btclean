import BtcLean.Impl.ISA.X86.Chain.GetAncestor

/-!
  # The second pointer of a new index entry in Core on x86-64

  `BuildSkip` sets the pointer `pskip` of an entry that already has its height
  and the pointer to the previous entry. An entry without a previous block
  keeps the pointer.

  Checked claims:
  * `leads_buildSkip`: the pointer leads to the entry at `skipHeight`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {rest : Branch}

set_option maxRecDepth 65536 in
/-- `BuildSkip` sets the second pointer of the entry RDI on top of the branch
`rest`. -/
theorem leads_buildSkip (host : Host p lib fs) (code : Linked p CoreHeaderAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 56#64, 56)) (top : Shown (reads p) 8 (r 4, 8))
    (object : Owned (reads p) (writes p) 8 (r 7, 28))
    (gap : Apart (r 4 - 56#64, 56) (r 7, 28)) (upper : Apart (r 4, 8) (r 7, 28))
    (chain : BranchAt (user p) rest m) (small : rest.length < 2 ^ 31)
    (previous : readLE m (r 7 + 8#64) 8 = rest.tip)
    (height : readLE m (r 7 + 24#64) 4 = BitVec.ofNat 64 rest.length) :
    Leads p lib ⟨coreAMD64BuildSkipBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64BuildSkipBase, r, f, m, fs⟩ [(r 4 - 56#64, 56), (r 7 + 16#64, 8)]
        fun _ heap => readLE heap (r 7 + 16#64) 8 = if rest = [] then readLE m (r 7 + 16#64) 8 else
          (rest.below (skipHeight rest.length)).tip) := by
  have ⟨guard, guardFixed, keep, _, null⟩ := host
  have code' := code .buildSkip
  cases rest with
  | nil =>
    rw [Branch.tip] at previous
    x_run code' 67
    x_run code'
    x_run code'
    x_return
    rw [ite_eq_left trivial]
    x_fact
  | cons e rest =>
    obtain ⟨shown, fixed⟩ := chain.1.links.user
    have live := host.live (a := e.1) (by region)
    rw [Branch.tip] at previous
    rw [List.length_cons] at height small ⊢
    rw [ite_eq_right (List.cons_ne_nil _ _)]
    have call (u : Nat → Word) (g : Flags) (heap : Memory)
        (code : Linked p CoreHeaderAMD64.image heap) (chain : BranchAt (user p) (e :: rest) heap)
        (u4 : u 4 = r 4 - 24#64) (u3 : u 3 = r 7) (u7 : u 7 = e.1)
        (u6 : u 6 = BitVec.ofNat 64 (skipHeight (rest.length + 1)))
        (kept : Keeps [5, 12, 13, 14, 15, 48] u r)
        (s3 : readLE heap (r 4 - 8#64) 8 = r 3)
        (sg : readLE heap (r 4 - 16#64) 8 = readLE m (fs + 40#64) 8)
        (changes : Changes [(r 4 - 56#64, 56), (r 7 + 16#64, 8)] m heap) :
        Leads p lib ⟨coreAMD64BuildSkipBase + 58#64, u, g, heap, fs⟩
          (Returned saved ⟨coreAMD64BuildSkipBase, r, f, m, fs⟩
            [(r 4 - 56#64, 56), (r 7 + 16#64, 8)] fun _ heap => readLE heap (r 7 + 16#64) 8 =
              (Branch.below (e :: rest) (skipHeight (rest.length + 1))).tip) := by
      have code' := code .buildSkip
      have lower : skipHeight (rest.length + 1) < (e :: rest).length := skipHeight_lt (by omega)
      x_run code'
      x_call leads_getAncestor host code (es := e :: rest)
        (tip := Eq.trans (by x_fact) (show e.1 = Branch.tip (e :: rest) from rfl))
        (target := by x_fact; exact narrow_ofNat _) with q heap' changes' found
      have code' := code .buildSkip
      x_run code'
      x_run code'
      x_return
      x_fact
    have one := less (a := rest.length + 1) 1 18446744073709551615 rfl (by omega)
    have number : (BitVec.ofNat 32 (rest.length + 1)).toInt = (rest.length + 1 : Nat) :=
      toInt_small32 small
    x_run code' 67
    refine leads_branch (fun none => absurd none live) fun _ => ?_
    x_run code' 58
    simp only [narrow_ofNat, number]
    refine leads_branch (fun low => ?_) fun high => ?_
    · refine call _ _ _ code chain ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try x_fact
      rw [skipHeight, ite_eq_left (by omega)]
    · x_run code' 58 96
      have wide : (BitVec.ofNat 32 (rest.length + 1)).setWidth 64 =
          BitVec.ofNat 64 (rest.length + 1) := wide_small (by omega)
      simp only [wide, parity]
      refine leads_branch (fun even => ?_) fun odd => ?_
      · refine call _ _ _ code chain ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try x_fact
        rw [one, ← even_skip even (by omega) small, BitVec.and_comm]
      · x_run code' 58
        refine call _ _ _ code chain ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try x_fact
        rw [one, narrow_ofNat, minus 2 (by omega) (by decide),
          ← odd_skip (by omega) (by omega) small]

end BtcLean.Impl.ISA.X86.Chain
