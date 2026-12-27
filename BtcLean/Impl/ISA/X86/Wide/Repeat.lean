import BtcLean.Impl.ISA.Symbolic.Copies
import BtcLean.Impl.ISA.X86.Wide.Call
import BtcLean.Impl.ISA.X86.Wide.Rules

/-!
  # Repeated stores and copies on the wide x86-64 machine

  The compiler clears long ranges with one instruction. The model gives the
  new memory as a function. A proof needs less: what changed and what is
  there now.

  Checked claims:
  * `after_filled` and `after_copied`: the states behind the instructions.
  * `leads_cleared`: a proof may forget how the range was cleared.
  * `leads_copied`: the same for a repeated copy of separate ranges.
-/

namespace BtcLean.Impl.ISA.X86.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic

variable {p : Permissions} {lib : Library} {post : State → Prop} {pc : Word} {r : Nat → Word}
  {f : Flags} {m heap : Memory} {fs dst src : Word} {n k al be : Nat} {next : State → Prop}

/-- The state behind a repeated store. -/
theorem after_filled : After (filled ⟨pc, r, f, m, fs⟩ k heap) next =
    ((r 48).getLsbD 0 = false ∧ next ⟨pc,
      put (put r 1 0#64) 7 (r 7 + BitVec.ofNat 64 (k * (r 1).toNat)), f, heap, fs⟩) := by
  rw [filled, after_if, after_some]
  rfl

/-- The state behind a repeated copy. -/
theorem after_copied : After (copied ⟨pc, r, f, m, fs⟩) next =
    (((r 48).getLsbD 0 = false ∧ SeparateWords (r 6) (r 7) (r 1).toNat) ∧ next ⟨pc,
      put (put (put r 1 0#64) 6 (r 6 + BitVec.ofNat 64 (8 * (r 1).toNat)))
        7 (r 7 + BitVec.ofNat 64 (8 * (r 1).toNat)), f,
      copyWords m (r 6) (r 7) (r 1).toNat, fs⟩) := by
  rw [copied, after_if, after_some]
  rfl

/-- The condition of a repeated copy follows from the regions. -/
theorem separate {read : Word → Prop} (one : Shown read al (src, 8 * n))
    (two : Shown read be (dst, 8 * n)) (gap : Apart (dst, 8 * n) (src, 8 * n)) :
    SeparateWords src dst n := by
  refine ⟨one.read.1, two.read.1, ?_⟩
  have low := one.read.1
  have high := two.read.1
  dsimp only at low high
  by_contra near
  have first := gap src
  have second := gap dst
  simp only [Hits, BitVec.sub_self, BitVec.toNat_ofNat, BitVec.toNat_sub] at first second
  omega

private theorem cell (lt : k < 8 * n) (small : 8 * n ≤ 2 ^ 64) :
    (dst + BitVec.ofNat 64 k - dst).toNat = k := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt small)]

/-- Forget how a range was cleared. -/
theorem leads_cleared (small : 8 * n ≤ 2 ^ 64)
    (next : ∀ heap, Changes [(dst, 8 * n)] m heap → Zeros heap dst (8 * n) →
      Frozen (user p) (repeatWord m dst n 0#64) heap → Leads p lib ⟨pc, r, f, heap, fs⟩ post) :
    Leads p lib ⟨pc, r, f, repeatWord m dst n 0#64, fs⟩ post := by
  refine next _ (fun x out => ite_eq_right (Nat.not_lt.mpr (out _ (.head _)))) (fun i lt => ?_)
    fun _ _ => rfl
  dsimp only [repeatWord]
  rw [cell lt small, ite_eq_left lt, BitVec.zero_ushiftRight]
  rfl

/-- Forget how a range was copied. -/
theorem leads_copied (small : 8 * n ≤ 2 ^ 64)
    (next : ∀ heap, Changes [(dst, 8 * n)] m heap → Copy m heap dst src (8 * n) →
      Frozen (user p) (copyWords m src dst n) heap → Leads p lib ⟨pc, r, f, heap, fs⟩ post) :
    Leads p lib ⟨pc, r, f, copyWords m src dst n, fs⟩ post := by
  refine next _ (fun x out => ite_eq_right (Nat.not_lt.mpr (out _ (.head _)))) (fun i lt => ?_)
    fun _ _ => rfl
  have at_ : dst + BitVec.ofNat 64 i - dst = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  dsimp only [copyWords]
  rw [cell lt small, ite_eq_left lt, at_]

end BtcLean.Impl.ISA.X86.Wide
