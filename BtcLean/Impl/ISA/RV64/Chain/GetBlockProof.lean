import BtcLean.Consensus.Pow.Work
import BtcLean.Impl.ISA.BlockImages.CoreHeaderRV64
import BtcLean.Impl.ISA.RV64.Chain.SetCompact
import BtcLean.Impl.ISA.RV64.Chain.UintDiv
import BtcLean.Impl.ISA.RV64.Chain.UintEqual
import BtcLean.Impl.ISA.Symbolic.Sum

/-!
  # The work of a block in Core on RV64

  `GetBlockProof` decodes the target of an index entry and returns the
  expected number of hashes for it. The compiler expanded the two additions
  and the complement into loops over the words.

  Checked claims:
  * `leads_getBlockProof`: the function writes `Consensus.Pow.blockProof` of
    the bits of the entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {u : Nat → Word} {heap : Memory} {i c v : Nat} {bits : UInt32}

/-- What the function saved and the registers that it keeps. -/
private structure Frame (cell : Word) (r : Nat → Word) (m : Memory) (u : Nat → Word)
    (heap : Memory) : Prop where
  u2 : u 2 = r 2 - 368#64
  u8 : u 8 = r 10
  u18 : u 18 = cell
  kept : Keeps [3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  sg : readLE heap (r 2 - 40#64) 8 = readLE m cell 8
  changes : Changes [(r 10, 32), (r 2 - 4768#64, 4768)] m heap

/-- The function returns the pointer to a number. -/
private abbrev Gives (r : Nat → Word) (m : Memory) (v : Nat) : State → Prop :=
  Returned ⟨coreRV64GetBlockProofBase, r, m⟩ [(r 10, 32), (r 2 - 4768#64, 4768)] fun q heap =>
    q 10 = r 10 ∧ number heap (r 10) 32 = v

set_option maxRecDepth 65536 in
/-- The return. -/
private theorem finish (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4768#64, 4768))
    (dst : Owned p.readable p.writable 4 (r 10, 32)) (_ : Apart (r 2 - 4768#64, 4768) (r 10, 32))
    (code : Linked p CoreHeaderRV64.image heap) (frame : Frame cell r m u heap)
    (value : number heap (r 10) 32 = v) :
    Leads p lib ⟨coreRV64GetBlockProofBase + 110#64, u, heap⟩ (Gives r m v) := by
  obtain ⟨u2, u8, u18, kept, s1, s8, s9, s18, sg, changes⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
  have code' := code .getBlockProof
  rv_run code'
  rv_run code'
  rv_return
  exact ⟨trivial, value⟩

set_option maxRecDepth 65536 in
/-- The function returns zero for a target that no hash meets. -/
private theorem clear (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4768#64, 4768))
    (dst : Owned p.readable p.writable 4 (r 10, 32)) (gap : Apart (r 2 - 4768#64, 4768) (r 10, 32))
    (code : Linked p CoreHeaderRV64.image heap) (frame : Frame cell r m u heap) :
    Leads p lib ⟨coreRV64GetBlockProofBase + 78#64, u, heap⟩ (Gives r m 0) := by
  have finish := fun u heap => finish (u := u) (heap := heap) (v := 0) host link stack dst gap
  obtain ⟨u2, u8, u18, kept, s1, s8, s9, s18, sg, changes⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
  have code' := code .getBlockProof
  rv_run code' 110
  refine finish _ _ code (by constructor <;> rv_fact) ?_
  refine number_zero fun i lt => ?_
  interval_cases i <;>
    simp only [limb, Nat.mul_zero, Nat.reduceMul, BitVec.add_zero, readMemory] <;> rfl

set_option maxRecDepth 65536 in
/-- The first addition: the target and one. -/
private theorem raise {start : Memory} {post : State → Prop} (host : Host p lib cell m)
    (stack : Owned p.readable p.writable 16 (r 2 - 4768#64, 4768))
    (code : Linked p CoreHeaderRV64.image heap) (uint : Linked p CoreUintRV64.image heap)
    (frame : Frame cell r m u heap)
    (u9 : u 9 = r 2 - 72#64) (u10 : u 10 = r 2 - 328#64) (u16 : u 16 = r 2 - 104#64)
    (u14 : u 14 = r 2 - 104#64 + BitVec.ofNat 64 (4 * i))
    (u12 : u 12 = r 2 - 296#64 + BitVec.ofNat 64 (4 * i))
    (u15 : u 15 = BitVec.ofNat 64 c) (lt : i < 8)
    (since : Changes [(r 2 - 104#64, 32)] start heap)
    (now : Adding start heap (r 2 - 104#64) (r 2 - 296#64) i c)
    (more : ∀ u heap, Linked p CoreHeaderRV64.image heap →
      Linked p CoreUintRV64.image heap → Frame cell r m u heap →
      u 9 = r 2 - 72#64 → u 10 = r 2 - 328#64 → u 16 = r 2 - 104#64 →
      Changes [(r 2 - 104#64, 32)] start heap → number heap (r 2 - 104#64) 32 =
        (number start (r 2 - 104#64) 32 + number start (r 2 - 296#64) 32) % 2 ^ 256 →
      Leads p lib ⟨coreRV64GetBlockProofBase + 262#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64GetBlockProofBase + 236#64, u, heap⟩ post := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  induction h : 8 - i generalizing i c u heap with
  | zero => omega
  | succ n ih =>
    have few := now.2.1
    obtain ⟨u2, u8, u18, kept, s1, s8, s9, s18, sg, changes⟩ := frame
    rw [read_changes since (by region)] at s1 s8 s9 s18 sg
    have code' := code .getBlockProof
    rv_run code'
    have place := near_base (r 2) (BitVec.ofNat 64 (4 * i)) (a := 18446744073709551512) (b := 104)
      rfl
    have one := now.load lt
    have two : readLE start (r 2 + (18446744073709551320#64 + BitVec.ofNat 64 (4 * i))) 4 =
        BitVec.ofNat 64 (limb start (r 2 - 296#64) i) := by
      rw [near_base _ _ (b := 296) rfl, readLE_limb]
    rw [← place] at one
    have next := now.step lt
    rw [← place] at next
    have low := next.2.1
    have small := limb_lt start (r 2 - 104#64) i
    have small' := limb_lt start (r 2 - 296#64) i
    rw [one, two, ← BitVec.ofNat_add (limb start (r 2 - 104#64) i), ← BitVec.ofNat_add c]
      at code uint ⊢
    rw [step_up, upper_half (by omega)]
    clear one two place now
    generalize limb start (r 2 - 104#64) i + limb start (r 2 - 296#64) i = x at *
    by_cases last : i = 7
    · rw [ite_eq_left (by rw [last]; simp)]
      exact more _ _ code uint (by constructor <;> rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
        (by region) (next.done (by omega))
    · rw [ite_eq_right (far_ne _ (by omega)).symm]
      exact ih (i := i + 1) code uint (by constructor <;> rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by omega) (by region) next (by omega)

set_option maxRecDepth 65536 in
/-- The second addition: the quotient and one. -/
private theorem bump {start : Memory} {post : State → Prop} (host : Host p lib cell m)
    (stack : Owned p.readable p.writable 16 (r 2 - 4768#64, 4768))
    (code : Linked p CoreHeaderRV64.image heap) (frame : Frame cell r m u heap)
    (u9 : u 9 = r 2 - 72#64) (u10 : u 10 = r 2 - 40#64)
    (u14 : u 14 = r 2 - 72#64 + BitVec.ofNat 64 (4 * i))
    (u12 : u 12 = r 2 - 200#64 + BitVec.ofNat 64 (4 * i))
    (u15 : u 15 = BitVec.ofNat 64 c) (lt : i < 8)
    (since : Changes [(r 2 - 72#64, 32)] start heap)
    (now : Adding start heap (r 2 - 72#64) (r 2 - 200#64) i c)
    (more : ∀ u heap, Linked p CoreHeaderRV64.image heap → Frame cell r m u heap →
      u 9 = r 2 - 72#64 → number heap (r 2 - 72#64) 32 =
        (number start (r 2 - 72#64) 32 + number start (r 2 - 200#64) 32) % 2 ^ 256 →
      Leads p lib ⟨coreRV64GetBlockProofBase + 394#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64GetBlockProofBase + 368#64, u, heap⟩ post := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  induction h : 8 - i generalizing i c u heap with
  | zero => omega
  | succ n ih =>
    have few := now.2.1
    obtain ⟨u2, u8, u18, kept, s1, s8, s9, s18, sg, changes⟩ := frame
    rw [read_changes since (by region)] at s1 s8 s9 s18 sg
    have code' := code .getBlockProof
    rv_run code'
    have place := near_base (r 2) (BitVec.ofNat 64 (4 * i)) (a := 18446744073709551544) (b := 72)
      rfl
    have one := now.load lt
    have two : readLE start (r 2 + (18446744073709551416#64 + BitVec.ofNat 64 (4 * i))) 4 =
        BitVec.ofNat 64 (limb start (r 2 - 200#64) i) := by
      rw [near_base _ _ (b := 200) rfl, readLE_limb]
    rw [← place] at one
    have next := now.step lt
    rw [← place] at next
    have low := next.2.1
    have small := limb_lt start (r 2 - 72#64) i
    have small' := limb_lt start (r 2 - 200#64) i
    rw [one, two, ← BitVec.ofNat_add (limb start (r 2 - 72#64) i), ← BitVec.ofNat_add c]
      at code ⊢
    rw [step_up, upper_half (by omega)]
    clear one two place now
    generalize limb start (r 2 - 72#64) i + limb start (r 2 - 200#64) i = x at *
    by_cases last : i = 7
    · rw [ite_eq_left (by rw [last]; simp)]
      exact more _ _ code (by constructor <;> rv_fact) (by rv_fact) (next.done (by omega))
    · rw [ite_eq_right (far_ne _ (by omega))]
      exact ih (i := i + 1) code (by constructor <;> rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_fact) (by omega) (by region) next (by omega)

set_option maxRecDepth 65536 in
/-- The copy of the sum to the result. -/
private theorem store (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4768#64, 4768))
    (dst : Owned p.readable p.writable 4 (r 10, 32)) (gap : Apart (r 2 - 4768#64, 4768) (r 10, 32))
    (code : Linked p CoreHeaderRV64.image heap) (frame : Frame cell r m u heap)
    (u9 : u 9 = r 2 - 72#64) (value : number heap (r 2 - 72#64) 32 = v) :
    Leads p lib ⟨coreRV64GetBlockProofBase + 394#64, u, heap⟩ (Gives r m v) := by
  have finish := fun u heap => finish (u := u) (heap := heap) (v := v) host link stack dst gap
  obtain ⟨u2, u8, u18, kept, s1, s8, s9, s18, sg, changes⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
  have code' := code .getBlockProof
  rv_run code'
  rv_call leads_copy cover (al := 8) (be := 4) with q next changes' ⟨result, copied⟩
  have copied := copied.number
  have code' := code .getBlockProof
  rv_run code' 110
  refine finish _ _ code (by constructor <;> rv_fact) (copied.trans ?_)
  refine Eq.trans (number_same (m := heap) (a := r 2 - 72#64) ?_ ?_ ?_ ?_) value <;> rv_fact

private theorem one_more {a b : Nat} (h : a = v) (k : b = 1) :
    (a + b) % 2 ^ 256 = (v + 1) % 2 ^ 256 := by rw [h, k]

set_option maxRecDepth 65536 in
/-- The part after the division: one more and the copy to the result. -/
private theorem last (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4768#64, 4768))
    (dst : Owned p.readable p.writable 4 (r 10, 32)) (gap : Apart (r 2 - 4768#64, 4768) (r 10, 32))
    (code : Linked p CoreHeaderRV64.image heap) (frame : Frame cell r m u heap)
    (u9 : u 9 = r 2 - 72#64) (u10 : u 10 = r 2 - 136#64)
    (value : number heap (r 2 - 136#64) 32 = v) :
    Leads p lib ⟨coreRV64GetBlockProofBase + 316#64, u, heap⟩
      (Gives r m ((v + 1) % 2 ^ 256)) := by
  have finish := fun u heap => finish (u := u) (heap := heap) (v := (v + 1) % 2 ^ 256)
    host link stack dst gap
  have bump := fun u heap => bump (u := u) (heap := heap) (start := heap) (i := 0) (c := 0)
    (post := Gives r m ((v + 1) % 2 ^ 256)) host stack
  have start' := host
  obtain ⟨u2, u8, u18, kept, s1, s8, s9, s18, sg, changes⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
  have code' := code .getBlockProof
  rv_run code'
  rv_call leads_copy cover (al := 8) (be := 8) with q next changes' ⟨result, copied⟩
  have copied := copied.number
  have code' := code .getBlockProof
  rv_run code' 368
  refine bump _ _ code (by constructor <;> rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
    (by rv_fact) (by rv_fact) (by decide) (fun _ _ => rfl) .start
    fun u out code frame u9 sum => ?_
  refine store start' link stack dst gap code frame u9 (sum.trans (one_more ?_ ?_))
  · refine Eq.trans (number_same (m := heap) (a := r 2 - 136#64) ?_ ?_ ?_ ?_) value <;> rv_fact
  · refine number_word (by decide) ?_ ?_ ?_ ?_ <;> rv_fact

set_option maxRecDepth 65536 in
/-- The complement of the target. -/
private theorem complement {post : State → Prop} (host : Host p lib cell m)
    (stack : Owned p.readable p.writable 16 (r 2 - 4768#64, 4768))
    (code : Linked p CoreHeaderRV64.image heap) (uint : Linked p CoreUintRV64.image heap)
    (frame : Frame cell r m u heap) (u9 : u 9 = r 2 - 360#64)
    (more : ∀ u next, Linked p CoreHeaderRV64.image next → Linked p CoreUintRV64.image next →
      Frame cell r m u next → u 9 = r 2 - 360#64 → u 10 = r 2 - 328#64 → u 12 = r 2 - 296#64 →
      number next (r 2 - 360#64) 32 = number heap (r 2 - 360#64) 32 →
      number next (r 2 - 328#64) 32 + number heap (r 2 - 360#64) 32 + 1 = 2 ^ 256 →
      Leads p lib ⟨coreRV64GetBlockProofBase + 192#64, u, next⟩ post) :
    Leads p lib ⟨coreRV64GetBlockProofBase + 152#64, u, heap⟩ post := by
  obtain ⟨u2, u8, u18, kept, s1, s8, s9, s18, sg, changes⟩ := frame
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  have code' := code .getBlockProof
  rv_run code'
  iterate 3
    rw [ite_eq_right (by simp)]
    rv_run code'
  refine more _ _ code uint (by constructor <;> rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
    (number_same ?_ ?_ ?_ ?_) (number_not ?_ ?_ ?_ ?_)
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The division. -/
private theorem quotient {n d : Nat} (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4768#64, 4768))
    (dst : Owned p.readable p.writable 4 (r 10, 32)) (gap : Apart (r 2 - 4768#64, 4768) (r 10, 32))
    (code : Linked p CoreHeaderRV64.image heap) (uint : Linked p CoreUintRV64.image heap)
    (frame : Frame cell r m u heap) (u9 : u 9 = r 2 - 72#64) (u10 : u 10 = r 2 - 136#64)
    (u11 : u 11 = r 2 - 264#64) (num : number heap (r 2 - 136#64) 32 = n)
    (den : number heap (r 2 - 264#64) 32 = d) (some : d ≠ 0) :
    Leads p lib ⟨coreRV64GetBlockProofBase + 308#64, u, heap⟩
      (Gives r m ((n / d + 1) % 2 ^ 256)) := by
  have last := fun u heap => last (u := u) (heap := heap) (v := n / d) host link stack dst gap
  obtain ⟨u2, u8, u18, kept, s1, s8, s9, s18, sg, changes⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
  have host : Host p lib cell heap :=
    ⟨slot, slotFixed, by rv_fact, guard, guardFixed, keep, cover, null⟩
  have some : number heap (r 2 - 264#64) 32 ≠ 0 := by rwa [den]
  have code' := code .getBlockProof
  rv_run code'
  rv_call leads_uintDiv host uint with q next changes' ⟨result, value⟩
  rw [num, den] at value
  exact last _ _ code (by constructor <;> rv_fact) (by rv_fact) (by rv_fact) value

set_option maxRecDepth 65536 in
/-- The part for a target that is not zero. -/
private theorem work {t : Nat} (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4768#64, 4768))
    (dst : Owned p.readable p.writable 4 (r 10, 32)) (gap : Apart (r 2 - 4768#64, 4768) (r 10, 32))
    (code : Linked p CoreHeaderRV64.image heap) (uint : Linked p CoreUintRV64.image heap)
    (frame : Frame cell r m u heap) (u9 : u 9 = r 2 - 360#64)
    (value : number heap (r 2 - 360#64) 32 = t) (fits : t + 1 < 2 ^ 256) :
    Leads p lib ⟨coreRV64GetBlockProofBase + 152#64, u, heap⟩
      (Gives r m (((2 ^ 256 - 1 - t) / (t + 1) + 1) % 2 ^ 256)) := by
  have raise := fun u heap => raise (u := u) (heap := heap) (start := heap) (i := 0) (c := 0)
    (post := Gives r m (((2 ^ 256 - 1 - t) / (t + 1) + 1) % 2 ^ 256)) host stack
  have quotient := fun u heap => quotient (u := u) (heap := heap) (n := 2 ^ 256 - 1 - t)
    (d := t + 1) host link stack dst gap
  refine complement host stack code uint frame u9
    fun u next code uint frame u9 u10 u12 same other => ?_
  obtain ⟨u2, u8, u18, kept, s1, s8, s9, s18, sg, changes⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
  rw [value] at same other
  have code' := code .getBlockProof
  rv_run code' 236
  refine raise _ _ code uint (by constructor <;> rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
    (by rv_fact) (by rv_fact) (by rv_fact) (by decide) (fun _ _ => rfl) .start
    fun v out code uint frame v9 v10 v16 since sum => ?_
  replace sum := sum.trans (one_more (v := t) (Eq.trans (number_same (m := next)
    (a := r 2 - 360#64) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)) same)
    (number_word (by decide) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)))
  rw [Nat.mod_eq_of_lt fits] at sum
  have other := (number_changes (a := r 2 - 328#64) (n := 32) since (by region)).trans
    ((number_changes (rs := [(r 2 - 296#64, 32), (r 2 - 104#64, 32)]) (m := next) (by region)
      (by region)).trans (show _ = 2 ^ 256 - 1 - t by omega))
  clear u9 u10 u12 same u2 u8 u18 kept s1 s8 s9 s18 sg changes since
  obtain ⟨v2, v8, v18, kept, s1, s8, s9, s18, sg, changes⟩ := frame
  have code' := code .getBlockProof
  rv_run code' 308
  refine quotient _ _ code uint (by constructor <;> rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
    (Eq.trans (number_same (m := out) (a := r 2 - 328#64) ?_ ?_ ?_ ?_) other)
    (Eq.trans (number_same (m := out) (a := r 2 - 104#64) ?_ ?_ ?_ ?_) sum) (Nat.succ_ne_zero t)
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- `GetBlockProof` writes the work of the entry A1 to the number A0. -/
theorem leads_getBlockProof (host : Host p lib cell m) (code : Linked p CoreHeaderRV64.image m)
    (uint : Linked p CoreUintRV64.image m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4768#64, 4768))
    (dst : Owned p.readable p.writable 4 (r 10, 32)) (gap : Apart (r 2 - 4768#64, 4768) (r 10, 32))
    (src : Shown p.readable 4 (r 11 + 132#64, 4))
    (value : readLE m (r 11 + 132#64) 4 = bits.toBitVec.setWidth 64) :
    Leads p lib ⟨coreRV64GetBlockProofBase, r, m⟩
      (Returned ⟨coreRV64GetBlockProofBase, r, m⟩ [(r 10, 32), (r 2 - 4768#64, 4768)]
        fun q heap => q 10 = r 10 ∧ number heap (r 10) 32 = blockProof bits) := by
  have clear := fun u heap => clear (u := u) (heap := heap) host link stack dst gap
  have work := fun u heap => work (u := u) (heap := heap) (t := setCompact bits)
    host link stack dst gap
  have one := host.live (a := r 2 + 18446744073709551254#64) (by region)
  have two := host.live (a := r 2 + 18446744073709551255#64) (by region)
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
  have code' := code .getBlockProof
  rv_run code'
  rv_call leads_setCompact host uint (bits := bits) with q heap changes ⟨result, target, neg, over⟩
  rw [← sub_literal _ (b := 360) (c := 18446744073709551256) rfl] at target
  have code' := code .getBlockProof
  rv_run code' 78
  simp only [flag_zero]
  refine leads_branch (fun positive => ?_) fun negative => ?_
  · rv_run code' 78
    simp only [flag_zero]
    refine leads_branch (fun small => ?_) fun large => ?_
    · rv_run code' 78
      rv_call leads_uintEqual host uint with q last changes equal
      rw [← sub_literal _ (b := 360) (c := 18446744073709551256) rfl, target,
        show (0#64).toNat = 0 from rfl] at equal
      have target := (number_changes changes (by region)).trans target
      have code' := code .getBlockProof
      by_cases zero : setCompact bits = 0
      · rw [ite_eq_left zero] at equal
        rv_run code' 78 152
        rw [blockProof, ite_eq_left (by simp [zero])]
        exact clear _ _ code (by constructor <;> rv_fact)
      · rw [ite_eq_right zero] at equal
        rv_run code' 78 152
        have value : blockProof bits =
            ((2 ^ 256 - 1 - setCompact bits) / (setCompact bits + 1) + 1) % 2 ^ 256 := by
          have fits := blockProof_lt bits
          rw [blockProof, ite_eq_right (by simp [zero, positive, small])] at fits ⊢
          exact (Nat.mod_eq_of_lt fits).symm
        rw [value]
        exact work _ _ code uint (by constructor <;> rv_fact) (by rv_fact) target
          (setCompact_add_one_lt bits)
    · rw [blockProof, ite_eq_left (by simp [Bool.eq_true_of_not_eq_false large])]
      exact clear _ _ code (by constructor <;> rv_fact)
  · rw [blockProof, ite_eq_left (by simp [Bool.eq_true_of_not_eq_false negative])]
    exact clear _ _ code (by constructor <;> rv_fact)

end BtcLean.Impl.ISA.RV64.Chain
