import BtcLean.Consensus.Pow.Work
import BtcLean.Impl.ISA.BlockImages.CoreHeaderAMD64
import BtcLean.Impl.ISA.Symbolic.Sum
import BtcLean.Impl.ISA.X86.Chain.Numbers
import BtcLean.Impl.ISA.X86.Chain.SetCompact
import BtcLean.Impl.ISA.X86.Chain.UintDiv
import BtcLean.Impl.ISA.X86.Chain.UintEqual

/-!
  # The work of a block in Core on x86-64

  `GetBlockProof` decodes the target of an index entry and returns the
  expected number of hashes for it. The compiler expanded the two additions
  into loops over the words and the complement into vector instructions.

  Checked claims:
  * `leads_getBlockProof`: the function writes `Consensus.Pow.blockProof` of
    the bits of the entry.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (flag)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {u : Nat → Word} {g : Flags} {heap : Memory} {i c v : Nat} {bits : UInt32}

/-- What the function saved and the registers that it keeps. -/
private structure Frame (fs : Word) (r : Nat → Word) (m : Memory) (u : Nat → Word)
    (heap : Memory) : Prop where
  u4 : u 4 = r 4 - 376#64
  u3 : u 3 = r 7
  kept : Keeps [12, 13, 14, 15] u r
  forward : Forward u
  s5 : readLE heap (r 4 - 8#64) 8 = r 5
  s3 : readLE heap (r 4 - 16#64) 8 = r 3
  sg : readLE heap (r 4 - 32#64) 8 = readLE m (fs + 40#64) 8
  changes : Changes [(r 7, 32), (r 4 - 632#64, 632)] m heap

/-- The function returns the pointer to a number. -/
private abbrev Gives (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (v : Nat) :
    State → Prop :=
  Returned saved ⟨coreAMD64GetBlockProofBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 632#64, 632)]
    fun q heap => q 0 = r 7 ∧ number heap (r 7) 32 = v

set_option maxRecDepth 65536 in
/-- The return. -/
private theorem finish (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 632#64, 632)) (top : Shown (reads p) 8 (r 4, 8))
    (dst : Owned (reads p) (writes p) 4 (r 7, 32)) (_ : Apart (r 4 - 632#64, 632) (r 7, 32))
    (back : Apart (r 4, 8) (r 7, 32))
    (code : Linked p CoreHeaderAMD64.image heap) (frame : Frame fs r m u heap)
    (value : number heap (r 7) 32 = v) :
    Leads p lib ⟨coreAMD64GetBlockProofBase + 103#64, u, g, heap, fs⟩ (Gives r f m fs v) := by
  obtain ⟨u4, u3, kept, df, s5, s3, sg, changes⟩ := frame
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .getBlockProof
  x_run code'
  x_run code'
  x_return
  exact ⟨trivial, value⟩

set_option maxRecDepth 65536 in
/-- The function returns zero for a target that no hash meets. -/
private theorem clear (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 632#64, 632)) (top : Shown (reads p) 8 (r 4, 8))
    (dst : Owned (reads p) (writes p) 4 (r 7, 32)) (gap : Apart (r 4 - 632#64, 632) (r 7, 32))
    (back : Apart (r 4, 8) (r 7, 32))
    (code : Linked p CoreHeaderAMD64.image heap) (frame : Frame fs r m u heap) :
    Leads p lib ⟨coreAMD64GetBlockProofBase + 92#64, u, g, heap, fs⟩ (Gives r f m fs 0) := by
  have finish := fun u g heap => finish (u := u) (g := g) (f := f) (heap := heap) (v := 0)
    host link stack top dst gap back
  obtain ⟨u4, u3, kept, df, s5, s3, sg, changes⟩ := frame
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .getBlockProof
  x_run code' 103
  refine finish _ _ _ code (by constructor <;> x_fact)
    (number_word (by decide) ?_ ?_ ?_ ?_)
  all_goals x_fact

set_option maxRecDepth 65536 in
/-- The first addition: the target and one. -/
private theorem raise {start : Memory} {post : State → Prop} (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 632#64, 632))
    (code : Linked p CoreHeaderAMD64.image heap) (uint : Linked p CoreUintAMD64.image heap)
    (ones : Constant p coreAMD64OnesBase coreAMD64Ones heap)
    (frame : Frame fs r m u heap) (u8 : u 8 = r 4 - 40#64)
    (u2 : u 2 = r 4 - 72#64 + BitVec.ofNat 64 (4 * i))
    (u6 : u 6 = r 4 - 296#64 + BitVec.ofNat 64 (4 * i))
    (u0 : u 0 = BitVec.ofNat 64 c) (lt : i < 8)
    (since : Changes [(r 4 - 72#64, 32)] start heap)
    (now : Adding start heap (r 4 - 72#64) (r 4 - 296#64) i c)
    (more : ∀ u g heap, Linked p CoreHeaderAMD64.image heap →
      Linked p CoreUintAMD64.image heap → Constant p coreAMD64OnesBase coreAMD64Ones heap →
      Frame fs r m u heap →
      Changes [(r 4 - 72#64, 32)] start heap → number heap (r 4 - 72#64) 32 =
        (number start (r 4 - 72#64) 32 + number start (r 4 - 296#64) 32) % 2 ^ 256 →
      Leads p lib ⟨coreAMD64GetBlockProofBase + 286#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64GetBlockProofBase + 256#64, u, g, heap, fs⟩ post := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  induction h : 8 - i generalizing i c u g heap with
  | zero => omega
  | succ n ih =>
    have few := now.2.1
    obtain ⟨u4, u3, kept, df, s5, s3, sg, changes⟩ := frame
    rw [read_changes since (by region)] at s5 s3 sg
    have code' := code .getBlockProof
    x_run code' 286
    have place := near_base (r 4) (BitVec.ofNat 64 (4 * i)) (a := 18446744073709551544)
      (b := 72) rfl
    have one := now.load lt
    have two : readLE start (r 4 + (18446744073709551320#64 + BitVec.ofNat 64 (4 * i))) 4 =
        BitVec.ofNat 64 (limb start (r 4 - 296#64) i) := by
      rw [near_base _ _ (b := 296) rfl, readLE_limb]
    rw [← place] at one
    have next := now.step lt
    rw [← place] at next
    have low := next.2.1
    have small := limb_lt start (r 4 - 72#64) i
    have small' := limb_lt start (r 4 - 296#64) i
    rw [one, two, ← BitVec.ofNat_add (limb start (r 4 - 72#64) i), ← BitVec.ofNat_add c,
      store_low] at code uint ones ⊢
    rw [step_up, upper_half (by omega)]
    clear one two place now
    generalize limb start (r 4 - 72#64) i + limb start (r 4 - 296#64) i = x at *
    by_cases last : i = 7
    · rw [ite_eq_left (by rw [last]; simp)]
      exact more _ _ _ code uint ones (by constructor <;> x_fact) (by region) (next.done (by omega))
    · rw [ite_eq_right (far_ne _ (by omega)).symm]
      exact ih (i := i + 1) code uint ones (by constructor <;> x_fact) (by x_fact) (by x_fact)
        (by x_fact) (by x_fact) (by omega) (by region) next (by omega)

set_option maxRecDepth 65536 in
/-- The second addition: the quotient and one. -/
private theorem bump {start : Memory} {post : State → Prop} (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 632#64, 632))
    (code : Linked p CoreHeaderAMD64.image heap) (frame : Frame fs r m u heap)
    (u5 : u 5 = r 4 - 104#64)
    (u2 : u 2 = r 4 - 136#64 + BitVec.ofNat 64 (4 * i))
    (u6 : u 6 = r 4 - 200#64 + BitVec.ofNat 64 (4 * i))
    (u0 : u 0 = BitVec.ofNat 64 c) (lt : i < 8)
    (since : Changes [(r 4 - 136#64, 32)] start heap)
    (now : Adding start heap (r 4 - 136#64) (r 4 - 200#64) i c)
    (more : ∀ u g heap, Linked p CoreHeaderAMD64.image heap → Frame fs r m u heap →
      number heap (r 4 - 136#64) 32 =
        (number start (r 4 - 136#64) 32 + number start (r 4 - 200#64) 32) % 2 ^ 256 →
      Leads p lib ⟨coreAMD64GetBlockProofBase + 478#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64GetBlockProofBase + 448#64, u, g, heap, fs⟩ post := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  induction h : 8 - i generalizing i c u g heap with
  | zero => omega
  | succ n ih =>
    have few := now.2.1
    obtain ⟨u4, u3, kept, df, s5, s3, sg, changes⟩ := frame
    rw [read_changes since (by region)] at s5 s3 sg
    have code' := code .getBlockProof
    x_run code' 478
    have place := near_base (r 4) (BitVec.ofNat 64 (4 * i)) (a := 18446744073709551480)
      (b := 136) rfl
    have one := now.load lt
    have two : readLE start (r 4 + (18446744073709551416#64 + BitVec.ofNat 64 (4 * i))) 4 =
        BitVec.ofNat 64 (limb start (r 4 - 200#64) i) := by
      rw [near_base _ _ (b := 200) rfl, readLE_limb]
    rw [← place] at one
    have next := now.step lt
    rw [← place] at next
    have low := next.2.1
    have small := limb_lt start (r 4 - 136#64) i
    have small' := limb_lt start (r 4 - 200#64) i
    rw [one, two, ← BitVec.ofNat_add (limb start (r 4 - 136#64) i), ← BitVec.ofNat_add c,
      store_low] at code ⊢
    rw [step_up, upper_half (by omega)]
    clear one two place now
    generalize limb start (r 4 - 136#64) i + limb start (r 4 - 200#64) i = x at *
    by_cases last : i = 7
    · rw [ite_eq_left (by rw [last]; simp)]
      exact more _ _ _ code (by constructor <;> x_fact) (next.done (by omega))
    · rw [ite_eq_right (far_ne _ (by omega))]
      exact ih (i := i + 1) code (by constructor <;> x_fact) (by x_fact) (by x_fact)
        (by x_fact) (by x_fact) (by omega) (by region) next (by omega)

set_option maxRecDepth 65536 in
/-- The copy of the sum to the result. -/
private theorem store (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 632#64, 632)) (top : Shown (reads p) 8 (r 4, 8))
    (dst : Owned (reads p) (writes p) 4 (r 7, 32)) (gap : Apart (r 4 - 632#64, 632) (r 7, 32))
    (back : Apart (r 4, 8) (r 7, 32))
    (code : Linked p CoreHeaderAMD64.image heap) (frame : Frame fs r m u heap)
    (value : number heap (r 4 - 136#64) 32 = v) :
    Leads p lib ⟨coreAMD64GetBlockProofBase + 478#64, u, g, heap, fs⟩ (Gives r f m fs v) := by
  have finish := fun u g heap => finish (u := u) (g := g) (f := f) (heap := heap) (v := v)
    host link stack top dst gap back
  obtain ⟨u4, u3, kept, df, s5, s3, sg, changes⟩ := frame
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .getBlockProof
  x_run code' 103
  refine finish _ _ _ code (by constructor <;> x_fact) (Eq.trans (number_same (m := heap)
    (a := r 4 - 136#64) ?_ ?_ ?_ ?_) value)
  all_goals x_fact

private theorem flipped {a b t : Nat} (h : a + b + 1 = 2 ^ 256) (k : b = t) :
    a = 2 ^ 256 - 1 - t := by omega

private theorem one_more {a b : Nat} (h : a = v) (k : b = 1) :
    (a + b) % 2 ^ 256 = (v + 1) % 2 ^ 256 := by rw [h, k]

set_option maxRecDepth 65536 in
/-- The part after the division: one more and the copy to the result. -/
private theorem last (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 632#64, 632)) (top : Shown (reads p) 8 (r 4, 8))
    (dst : Owned (reads p) (writes p) 4 (r 7, 32)) (gap : Apart (r 4 - 632#64, 632) (r 7, 32))
    (back : Apart (r 4, 8) (r 7, 32))
    (code : Linked p CoreHeaderAMD64.image heap) (frame : Frame fs r m u heap)
    (u5 : u 5 = r 4 - 104#64) (u0 : u 0 = r 4 - 104#64)
    (one : number heap (r 4 - 200#64) 32 = 1) (value : number heap (r 4 - 104#64) 32 = v) :
    Leads p lib ⟨coreAMD64GetBlockProofBase + 384#64, u, g, heap, fs⟩
      (Gives r f m fs ((v + 1) % 2 ^ 256)) := by
  have store := fun u g heap => store (u := u) (g := g) (f := f) (heap := heap)
    (v := (v + 1) % 2 ^ 256) host link stack top dst gap back
  have bump := fun u g heap => bump (m := m) (u := u) (g := g) (heap := heap) (start := heap)
    (i := 0) (c := 0) (post := Gives r f m fs ((v + 1) % 2 ^ 256)) host stack
  obtain ⟨u4, u3, kept, df, s5, s3, sg, changes⟩ := frame
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .getBlockProof
  x_run code' 448
  refine bump _ _ _ code (by constructor <;> x_fact) (by x_fact) (by x_fact) (by x_fact)
    (by x_fact) (by decide) (fun _ _ => rfl) .start
    fun u g out code frame sum => store _ _ _ code frame (sum.trans (one_more ?_ ?_))
  · refine Eq.trans (number_same (m := heap) (a := r 4 - 104#64) ?_ ?_ ?_ ?_) value <;> x_fact
  · refine Eq.trans (number_same (m := heap) (a := r 4 - 200#64) ?_ ?_ ?_ ?_) one <;> x_fact

set_option maxRecDepth 65536 in
/-- The complement of the target and the division. -/
private theorem quotient {t : Nat} (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 632#64, 632)) (top : Shown (reads p) 8 (r 4, 8))
    (dst : Owned (reads p) (writes p) 4 (r 7, 32)) (gap : Apart (r 4 - 632#64, 632) (r 7, 32))
    (back : Apart (r 4, 8) (r 7, 32))
    (code : Linked p CoreHeaderAMD64.image heap) (uint : Linked p CoreUintAMD64.image heap)
    (ones : Constant p coreAMD64OnesBase coreAMD64Ones heap) (frame : Frame fs r m u heap)
    (one : number heap (r 4 - 200#64) 32 = 1) (value : number heap (r 4 - 360#64) 32 = t)
    (sum : number heap (r 4 - 72#64) 32 = t + 1) :
    Leads p lib ⟨coreAMD64GetBlockProofBase + 286#64, u, g, heap, fs⟩
      (Gives r f m fs (((2 ^ 256 - 1 - t) / (t + 1) + 1) % 2 ^ 256)) := by
  have last := fun u g heap => last (u := u) (g := g) (f := f) (heap := heap)
    (v := (2 ^ 256 - 1 - t) / (t + 1)) host link stack top dst gap back
  obtain ⟨u4, u3, kept, df, s5, s3, sg, changes⟩ := frame
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .getBlockProof
  x_run code'
  refine leads_have (fun next => number next (r 4 + 18446744073709551512#64) 32 =
      2 ^ 256 - 1 - t ∧ number next (r 4 + 18446744073709551352#64) 32 = t + 1 ∧
      number next (r 4 - 200#64) 32 = 1) ⟨flipped (number_not (m := heap)
        (a := r 4 - 360#64) ?_ ?_ ?_ ?_) value, Eq.trans (number_same (m := heap)
        (a := r 4 - 72#64) ?_ ?_ ?_ ?_) sum, Eq.trans (number_same (m := heap)
        (a := r 4 - 200#64) ?_ ?_ ?_ ?_) one⟩ fun ⟨num, den, one⟩ => ?_
  iterate 12 focus (x_fact; try rw [BitVec.xor_comm])
  have some := ne_of_eq_of_ne den (Nat.succ_ne_zero t)
  x_call leads_uintDiv host uint with q next changes ⟨result, quotient⟩
  refine last _ _ _ code (by constructor <;> x_fact) (by x_fact) (by x_fact)
    ((number_changes changes (by region)).trans one) ?_
  rwa [← sub_literal _ (b := 104) (c := 18446744073709551512) rfl] at quotient

set_option maxRecDepth 65536 in
/-- The part for a target that is not zero. -/
private theorem work {t : Nat} (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 632#64, 632)) (top : Shown (reads p) 8 (r 4, 8))
    (dst : Owned (reads p) (writes p) 4 (r 7, 32)) (gap : Apart (r 4 - 632#64, 632) (r 7, 32))
    (back : Apart (r 4, 8) (r 7, 32))
    (code : Linked p CoreHeaderAMD64.image heap) (uint : Linked p CoreUintAMD64.image heap)
    (ones : Constant p coreAMD64OnesBase coreAMD64Ones heap)
    (one : Constant p coreAMD64OneBase coreAMD64One heap) (frame : Frame fs r m u heap)
    (value : number heap (r 4 - 360#64) 32 = t) (fits : t + 1 < 2 ^ 256) :
    Leads p lib ⟨coreAMD64GetBlockProofBase + 158#64, u, g, heap, fs⟩
      (Gives r f m fs (((2 ^ 256 - 1 - t) / (t + 1) + 1) % 2 ^ 256)) := by
  have raise := fun u g heap => raise (m := m) (u := u) (g := g) (heap := heap) (start := heap)
    (i := 0) (c := 0) (post := Gives r f m fs (((2 ^ 256 - 1 - t) / (t + 1) + 1) % 2 ^ 256))
    host stack
  have quotient := fun u g heap => quotient (u := u) (g := g) (f := f) (heap := heap) (t := t)
    host link stack top dst gap back
  obtain ⟨u4, u3, kept, df, s5, s3, sg, changes⟩ := frame
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have shown : Shown (reads p) 16 (12693808#64, 16) := one.shown
  have fixed : Fixed (writes p) (12693808#64, 16) := one.fixed
  have low : readLE m 12693808#64 8 = 1#64 :=
    (read_changes changes (by region)).symm.trans (one.read 0 8 _ (by decide))
  have high : readLE m 12693816#64 8 = 0#64 :=
    (read_changes changes (by region)).symm.trans (one.read 8 8 _ (by decide))
  have code' := code .getBlockProof
  x_run code' 256
  refine raise _ _ _ code uint ones (by constructor <;> x_fact) (by x_fact) (by x_fact) (by x_fact)
    (by x_fact) (by decide) (fun _ _ => rfl) .start
    fun v g out code uint ones frame since sum => ?_
  replace sum := sum.trans (one_more (v := t) (Eq.trans (number_same (m := heap)
    (a := r 4 - 360#64) (by x_fact) (by x_fact) (by x_fact) (by x_fact)) value)
    (number_word (by decide) (by x_fact) (by x_fact) (by x_fact) (by x_fact)))
  rw [Nat.mod_eq_of_lt fits] at sum
  refine quotient _ _ _ code uint ones frame
    ((number_changes since (by region)).trans (number_word (by decide) ?_ ?_ ?_ ?_))
    ((number_changes since (by region)).trans (Eq.trans (number_same (m := heap)
      (a := r 4 - 360#64) ?_ ?_ ?_ ?_) value)) sum
  all_goals x_fact

set_option maxRecDepth 65536 in
/-- The part for a target without an error: the test for zero and the work. -/
private theorem measure (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 632#64, 632)) (top : Shown (reads p) 8 (r 4, 8))
    (dst : Owned (reads p) (writes p) 4 (r 7, 32)) (gap : Apart (r 4 - 632#64, 632) (r 7, 32))
    (back : Apart (r 4, 8) (r 7, 32))
    (code : Linked p CoreHeaderAMD64.image heap) (uint : Linked p CoreUintAMD64.image heap)
    (ones : Constant p coreAMD64OnesBase coreAMD64Ones heap)
    (one : Constant p coreAMD64OneBase coreAMD64One heap) (frame : Frame fs r m u heap)
    (u5 : u 5 = r 4 - 360#64) (target : number heap (r 4 - 360#64) 32 = setCompact bits)
    (positive : compactNegative bits = false) (small : compactOverflow bits = false) :
    Leads p lib ⟨coreAMD64GetBlockProofBase + 144#64, u, g, heap, fs⟩
      (Gives r f m fs (blockProof bits)) := by
  have clear := fun u g heap => clear (u := u) (g := g) (f := f) (heap := heap)
    host link stack top dst gap back
  have work := fun u g heap => work (u := u) (g := g) (f := f) (heap := heap)
    (t := setCompact bits) host link stack top dst gap back
  obtain ⟨u4, u3, kept, df, s5, s3, sg, changes⟩ := frame
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .getBlockProof
  x_run code' 92
  x_call leads_uintEqual host uint with q last changes equal
  rw [show (0#64).toNat = 0 from rfl] at equal
  have target := (number_changes changes (by region)).trans
    ((number_changes (rs := [(r 4 - 384#64, 8)]) (m := heap) (by region) (by region)).trans target)
  have code' := code .getBlockProof
  x_run code' 92 158
  by_cases zero : setCompact bits = 0
  · rw [ite_eq_left zero, ite_eq_right (by decide), blockProof, ite_eq_left (by simp [zero])]
    exact clear _ _ _ code (by constructor <;> x_fact)
  · rw [ite_eq_right zero, ite_eq_left (by decide)]
    have value : blockProof bits =
        ((2 ^ 256 - 1 - setCompact bits) / (setCompact bits + 1) + 1) % 2 ^ 256 := by
      have fits := blockProof_lt bits
      rw [blockProof, ite_eq_right (by simp [zero, positive, small])] at fits ⊢
      exact (Nat.mod_eq_of_lt fits).symm
    rw [value]
    exact work _ _ _ code uint ones one (by constructor <;> x_fact) target
      (setCompact_add_one_lt bits)

set_option maxRecDepth 65536 in
/-- `GetBlockProof` writes the work of the entry RSI to the number RDI. -/
theorem leads_getBlockProof (host : Host p lib fs) (code : Linked p CoreHeaderAMD64.image m)
    (uint : Linked p CoreUintAMD64.image m) (ones : Constant p coreAMD64OnesBase coreAMD64Ones m)
    (one : Constant p coreAMD64OneBase coreAMD64One m) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 632#64, 632))
    (top : Shown (reads p) 8 (r 4, 8)) (dst : Owned (reads p) (writes p) 4 (r 7, 32))
    (gap : Apart (r 4 - 632#64, 632) (r 7, 32)) (back : Apart (r 4, 8) (r 7, 32))
    (src : Shown (reads p) 4 (r 6 + 132#64, 4)) (_ : Apart (r 4 - 632#64, 632) (r 6 + 132#64, 4))
    (value : readLE m (r 6 + 132#64) 4 = bits.toBitVec.setWidth 64) :
    Leads p lib ⟨coreAMD64GetBlockProofBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64GetBlockProofBase, r, f, m, fs⟩
        [(r 7, 32), (r 4 - 632#64, 632)] fun q heap =>
          q 0 = r 7 ∧ number heap (r 7) 32 = blockProof bits) := by
  have clear := fun u g heap => clear (u := u) (g := g) (f := f) (heap := heap)
    host link stack top dst gap back
  have measure := fun u g heap => measure (u := u) (g := g) (f := f) (heap := heap) (bits := bits)
    host link stack top dst gap back
  have negLive := host.live (a := r 4 + 18446744073709551254#64) (by region)
  have overLive := host.live (a := r 4 + 18446744073709551255#64) (by region)
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .getBlockProof
  x_run code'
  x_call leads_setCompact host uint (bits := bits) with q heap changes ⟨result, target, neg, over⟩
  rw [← sub_literal _ (b := 360) (c := 18446744073709551256) rfl] at target
  have code' := code .getBlockProof
  x_run code' 92
  simp only [flag_test]
  refine leads_branch (fun positive => ?_) fun negative => ?_
  · x_run code' 92 144
    simp only [flag_test]
    refine leads_branch (fun small => ?_) fun large => ?_
    · exact measure _ _ _ code uint ones one (by constructor <;> x_fact) (by x_fact) target
        positive small
    · rw [blockProof, ite_eq_left (by simp [Bool.eq_true_of_not_eq_false large])]
      exact clear _ _ _ code (by constructor <;> x_fact)
  · rw [blockProof, ite_eq_left (by simp [Bool.eq_true_of_not_eq_false negative])]
    exact clear _ _ _ code (by constructor <;> x_fact)

end BtcLean.Impl.ISA.X86.Chain
