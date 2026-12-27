import BtcLean.Impl.ISA.RV64.Chain.MedianTimePast
import BtcLean.Impl.ISA.RV64.Chain.GetAncestor
import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.LockValues

/-!
  # The loop over the inputs in Core's sequence locks on RV64

  Checked claims:
  * `rounds`: from the head of the loop the function returns the locks that the
    specification computes for the remaining inputs.
  * `finish`: the function returns the two locks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.SequenceLoop

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {l : Int × Int} {i j n : Nat} {b v : Word} {xs : List TxIn} {hs : List Nat} {rest : Branch}
  {e : Word × BlockHeader}

/-- The memory that the function may change: its stack and the heights. -/
abbrev touched (r : Nat → Word) (b : Word) (n : Nat) : List (Word × Nat) :=
  [(r 2 - 4480#64, 4480), (b, 4 * n)]

/-- The function has returned the pair of locks. The upper half of A0 is
padding. -/
abbrev Told (r : Nat → Word) (m : Memory) (b : Word) (n : Nat) (l : Int × Int) :
    State → Prop :=
  Returned ⟨coreRV64CalculateSequenceLocksBase, r, m⟩ (touched r b n) fun q _ =>
    (q 10).setWidth 32 = BitVec.ofInt 32 l.1 ∧ q 11 = BitVec.ofInt 64 l.2 ∧ LockFits l

/-- What the return needs. -/
structure Ending (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (m : Memory)
    (b : Word) (n : Nat) (l : Int × Int) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreConnectRV64.image heap
  /-- Bytes that are not writable have their first values. -/
  still : Frozen p m heap
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 208#64
  /-- The lock by time. -/
  u9 : u 9 = BitVec.ofInt 64 l.2
  /-- The address of the guard. -/
  u18 : u 18 = cell
  /-- The lock by height. -/
  u27 : u 27 = BitVec.ofInt 64 l.1
  /-- The registers that the function does not use. -/
  kept : Keeps [3, 4] u r
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The caller's register 20. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The caller's register 21. -/
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- The caller's register 22. -/
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- The caller's register 23. -/
  s23 : readLE heap (r 2 - 72#64) 8 = r 23
  /-- The caller's register 24. -/
  s24 : readLE heap (r 2 - 80#64) 8 = r 24
  /-- The caller's register 25. -/
  s25 : readLE heap (r 2 - 88#64) 8 = r 25
  /-- The caller's register 26. -/
  s26 : readLE heap (r 2 - 96#64) 8 = r 26
  /-- The caller's register 27. -/
  s27 : readLE heap (r 2 - 104#64) 8 = r 27
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 120#64) 8 = readLE heap cell 8
  /-- The changed memory. -/
  changes : Changes (touched r b n) m heap

set_option maxRecDepth 65536 in
/-- The return. -/
theorem finish {u : Nat → Word} {heap : Memory} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4480#64, 4480))
    (fits : LockFits l)
    (ending : Ending p lib cell r m b n l u heap) :
    Leads p lib ⟨coreRV64CalculateSequenceLocksBase + 278#64, u, heap⟩ (Told r m b n l) := by
  obtain ⟨host, code, still, u2, u9, u18, u27, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24,
    s25, s26, s27, sg, changes⟩ := ending
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host
  have code' := code .calculateSequenceLocks
  rv_run code'
  rv_run code'
  rv_return
  refine ⟨?_, trivial, fits⟩
  rw [read_half]
  exact half_ofInt _

/-- The frame of a round. The registers belong to the input `i`, and the heights
from the index `j` have their first values. -/
structure Frame (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (m : Memory)
    (b v : Word) (hs : List Nat) (i j : Nat) (l : Int × Int) (u : Nat → Word) (heap : Memory) :
    Prop extends Ending p lib cell r m b hs.length l u heap where
  /-- The code of the block index. -/
  index : Linked p CoreHeaderRV64.image heap
  /-- The block. -/
  u8 : u 8 = r 13
  /-- The start of the inputs. -/
  u10 : u 10 = v
  /-- The end of the inputs. -/
  u16 : u 16 = v + BitVec.ofNat 64 (104 * hs.length)
  /-- The bit that selects a lock by time. -/
  u19 : u 19 = 4194304#64
  /-- The mask of the value. -/
  u21 : u 21 = 65535#64
  /-- The index of the input. -/
  u22 : u 22 = BitVec.ofNat 64 i
  /-- The transaction. -/
  u23 : u 23 = r 10
  /-- The offset of the input. -/
  u24 : u 24 = BitVec.ofNat 64 (104 * i)
  /-- The vector of heights. -/
  u25 : u 25 = r 12
  /-- One thirteenth. -/
  u26 : u 26 = 5675921253449092805#64
  /-- The mask of the shifted value. -/
  mask : readLE heap (r 2 - 208#64) 8 = 33553920#64
  /-- The heights. -/
  heights : HeightsAt b hs j heap

/-- What the function reads. -/
structure Setting (p : Permissions) (r : Nat → Word) (m : Memory) (b v : Word) (xs : List TxIn)
    (hs : List Nat) (e : Word × BlockHeader) (rest : Branch) : Prop where
  /-- The return address. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4480#64, 4480)
  /-- The header of the vector of inputs. -/
  header : Given p 8 (r 10, 24)
  /-- The start of the inputs. -/
  first : readLE m (r 10) 8 = v
  /-- The end of the inputs. -/
  last : readLE m (r 10 + 8#64) 8 = v + BitVec.ofNat 64 (104 * xs.length)
  /-- The inputs are in the lower half of the addresses. -/
  room : v.toNat + 104 * xs.length < 2 ^ 63
  /-- The inputs. -/
  rows : Rows p (InputAt p) 104 v xs m
  /-- The header of the vector of heights. -/
  table : Shown p.readable 8 (r 12, 16)
  /-- The start of the heights. -/
  start : readLE m (r 12) 8 = b
  /-- The function does not change this header. -/
  tableStack : Apart (r 2 - 4480#64, 4480) (r 12, 16)
  /-- The heights are elsewhere. -/
  tableHeights : Apart (b, 4 * hs.length) (r 12, 16)
  /-- The heights. -/
  heights : Owned p.readable p.writable 4 (b, 4 * hs.length)
  /-- The heights are not on the stack. -/
  heightsStack : Apart (r 2 - 4480#64, 4480) (b, 4 * hs.length)
  /-- There is one height for each input. -/
  same : hs.length = xs.length
  /-- The block and the branch below it. -/
  chain : BranchAt p (e :: rest) m
  /-- The block. -/
  tip : r 13 = e.1
  /-- The block is not the genesis block. -/
  some : rest ≠ []
  /-- No coin is above the block. -/
  low : ∀ h ∈ hs, h ≤ rest.length
  /-- The block is far below the largest number of 32 bits. -/
  small : rest.length + 2 ^ 16 ≤ 2 ^ 31

/-- What follows a round. -/
abbrev Rest (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (m : Memory)
    (b v : Word) (hs : List Nat) (i : Nat) (l : Int × Int) (post : State → Prop) : Prop :=
  ∀ u heap, Frame p lib cell r m b v hs i (i + 1) l u heap →
    Leads p lib ⟨coreRV64CalculateSequenceLocksBase + 198#64, u, heap⟩ post

set_option maxRecDepth 65536 in
/-- The end of a round. -/
theorem next {u : Nat → Word} {heap : Memory} {post : State → Prop}
    (set : Setting p r m b v xs hs e rest) (lt : i < hs.length)
    (frame : Frame p lib cell r m b v hs i (i + 1) l u heap)
    (stop : i + 1 = hs.length → ∀ u heap, Ending p lib cell r m b hs.length l u heap →
      Leads p lib ⟨coreRV64CalculateSequenceLocksBase + 278#64, u, heap⟩ post)
    (more : i + 1 < hs.length → ∀ u heap, Frame p lib cell r m b v hs (i + 1) (i + 1) l u heap →
      u 12 = b →
      Leads p lib ⟨coreRV64CalculateSequenceLocksBase + 222#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CalculateSequenceLocksBase + 198#64, u, heap⟩ post := by
  obtain ⟨⟨host, code, still, u2, u9, u18, u27, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24,
    s25, s26, s27, sg, changes⟩, index, u8, u10, u16, u19, u21, u22, u23, u24, u25, u26, mask,
      heights⟩ := frame
  obtain ⟨-, stack, -, -, -, room, -, table, start, tableStack, tableHeights, own, heightsStack,
    same, -, -, -, -, -⟩ := set
  have code' := code .calculateSequenceLocks
  rw [← same] at room
  rv_run code'
  simp only [BitVec.add_comm v, BitVec.add_sub_cancel, count_rows (k := 13) (i :=
    5675921253449092805) (n := hs.length) (by decide) (by omega)]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · rw [toNat_small (by omega), ← BitVec.ofNat_add, toNat_small (by omega)] at yes
    refine stop (by omega) _ _ ?_
    constructor <;> rv_fact
  · rw [toNat_small (by omega), ← BitVec.ofNat_add, toNat_small (by omega)] at no
    rv_run code' 222
    refine more (by omega) _ _ ?_ ?_
    · constructor
      · constructor <;> rv_fact
      case u22 =>
        simp only [↓readPut]
        exact (BitVec.ofNat_add ..).symm
      all_goals rv_fact
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- An input without a relative lock. The function overwrites its height. -/
theorem skipped {u : Nat → Word} {heap : Memory} {post : State → Prop} {x : TxIn}
    (set : Setting p r m b v xs hs e rest) (lt : i < hs.length)
    (input : InputAt p (v + BitVec.ofNat 64 (104 * i)) x m)
    (off : x.sequence &&& sequenceLockTimeDisableFlag ≠ 0)
    (frame : Frame p lib cell r m b v hs i i l u heap) (u12 : u 12 = b)
    (rest : Rest p lib cell r m b v hs i l post) :
    Leads p lib ⟨coreRV64CalculateSequenceLocksBase + 222#64, u, heap⟩ post := by
  obtain ⟨⟨host, code, still, u2, u9, u18, u27, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24,
    s25, s26, s27, sg, changes⟩, index, u8, u10, u16, u19, u21, u22, u23, u24, u25, u26, mask,
      heights⟩ := frame
  obtain ⟨-, stack, header, first, last, room, -, table, start, tableStack, tableHeights, own,
    heightsStack, same, -, -, -, -, -⟩ := set
  obtain ⟨⟨shown, fixed⟩, -, -, -, sequence⟩ := input
  obtain ⟨headShown, headFixed⟩ := header
  rw [← same] at last room
  have code' := code .calculateSequenceLocks
  have slot := height_owned own lt (by omega)
  have height := heights i (le_refl _) lt
  have part := height_part (b := b) lt (by omega)
  have gap := heightsStack.mono_right part
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  rv_run code'
  refine leads_branch (fun yes => ?_) fun no => absurd ((sequence_disabled _).mpr off) no
  rv_run code' 198
  have changes := changes_store changes part (.tail _ (.head _)) 0#64
  refine rest _ _ ?_
  · constructor
    · constructor <;> rv_fact
    case heights => exact heights.store (by omega) _
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- An input with a lock by height. -/
theorem byHeight {u : Nat → Word} {heap : Memory} {post : State → Prop} {x : TxIn}
    (set : Setting p r m b v xs hs e rest) (lt : i < hs.length) (fits : LockFits l)
    (input : InputAt p (v + BitVec.ofNat 64 (104 * i)) x m)
    (on : ¬x.sequence &&& sequenceLockTimeDisableFlag ≠ 0)
    (kind : x.sequence &&& sequenceLockTimeTypeFlag = 0)
    (frame : Frame p lib cell r m b v hs i i l u heap) (u12 : u 12 = b)
    (rest : Rest p lib cell r m b v hs i
      (max l.1 ((hs[i] : Int) + (relativeLockValue x.sequence : Int) - 1), l.2) post) :
    Leads p lib ⟨coreRV64CalculateSequenceLocksBase + 222#64, u, heap⟩ post := by
  obtain ⟨⟨host, code, still, u2, u9, u18, u27, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24,
    s25, s26, s27, sg, changes⟩, index, u8, u10, u16, u19, u21, u22, u23, u24, u25, u26, mask,
    heights⟩ := frame
  have few := set.low _ (List.getElem_mem lt)
  have small := set.small
  obtain ⟨-, stack, header, first, last, room, -, table, start, tableStack, tableHeights, own,
    heightsStack, same, -, -, -, -, -⟩ := set
  obtain ⟨⟨shown, fixed⟩, -, -, -, sequence⟩ := input
  rw [← same] at last room
  have code' := code .calculateSequenceLocks
  have slot := height_owned own lt (by omega)
  have height := heights i (le_refl _) lt
  have value := relative_lt x.sequence
  have low := fits.height
  generalize hs[i] = h at few height rest
  rv_run code'
  refine leads_branch (fun yes => absurd ((sequence_disabled _).mp yes) on) fun _ => ?_
  rv_run code' 198
  refine leads_branch (fun _ => ?_) fun no => absurd ((sequence_by_height _).mpr kind) no
  rv_run code' 198 268
  rw [sequence_value, narrow_ofNat h, signed_small (by omega), height_lock (by omega),
    toInt_ofInt (by omega) (by omega), toInt_ofInt (by omega) (by omega)]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · rv_run code' 198
    refine rest _ _ ?_
    constructor
    · constructor
      case u27 =>
        simp only [↓readPut]
        rw [signed_ofInt (by omega) (by omega), max_eq_right yes]
      all_goals rv_fact
    case heights => exact heights.next
    all_goals rv_fact
  · rv_run code' 198
    refine rest _ _ ?_
    constructor
    · constructor
      case u27 =>
        simp only [↓readPut]
        rw [signed_ofInt (by omega) (by omega), max_eq_left (by omega)]
      all_goals rv_fact
    case heights => exact heights.next
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- An input with a lock by time. -/
theorem byTime {u : Nat → Word} {heap : Memory} {post : State → Prop} {x : TxIn}
    (moves : lib.Covers (moveLibrary p))
    (set : Setting p r m b v xs hs e rest) (lt : i < hs.length) (fits : LockFits l)
    (input : InputAt p (v + BitVec.ofNat 64 (104 * i)) x m)
    (on : ¬x.sequence &&& sequenceLockTimeDisableFlag ≠ 0)
    (kind : ¬x.sequence &&& sequenceLockTimeTypeFlag = 0)
    (frame : Frame p lib cell r m b v hs i i l u heap) (u12 : u 12 = b)
    (next : Rest p lib cell r m b v hs i
      (l.1, max l.2 ((ancestorMedianTimePast rest.length rest.headers (hs[i] - 1) : Int) +
        (relativeLockSeconds x.sequence : Int) - 1)) post) :
    Leads p lib ⟨coreRV64CalculateSequenceLocksBase + 222#64, u, heap⟩ post := by
  obtain ⟨⟨host, code, still, u2, u9, u18, u27, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24,
    s25, s26, s27, sg, changes⟩, index, u8, u10, u16, u19, u21, u22, u23, u24, u25, u26, mask,
    heights⟩ := frame
  have few := set.low _ (List.getElem_mem lt)
  have small := set.small
  obtain ⟨-, stack, header, first, last, room, -, table, start, tableStack, tableHeights, own,
    heightsStack, same, chain, tip, some, -, -⟩ := set
  obtain ⟨⟨shown, fixed⟩, -, -, -, sequence⟩ := input
  obtain ⟨headShown, headFixed⟩ := header
  rw [← same] at last room
  have code' := code .calculateSequenceLocks
  have slot := height_owned own lt (by omega)
  have height := heights i (le_refl _) lt
  have value := relative_lt x.sequence
  have low := fits.time
  have pos := List.length_pos_iff.mpr some
  generalize hs[i] = h at few height next
  have below : (Branch.below (e :: rest) (h - 1)) = rest.below (h - 1) := below_cons (by omega)
  have chain := chain.frozen still
  have tip' : e.1 = Branch.tip (e :: rest) := rfl
  have lt' : h - 1 < (e :: rest).length := by rw [List.length_cons]; omega
  have keep := host.keep
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have full : rest.below (h - 1) ≠ [] := by
    refine List.length_pos_iff.mp ?_
    rw [length_below (by omega)]
    omega
  rv_run code'
  refine leads_branch (fun yes => absurd ((sequence_disabled _).mp yes) on) fun _ => ?_
  rv_run code'
  refine leads_branch (fun yes => absurd ((sequence_by_height _).mp yes) kind) fun _ => ?_
  rv_run code'
  rw [narrow_ofNat h, signed_small (by omega), less_one (by omega), height_below (by omega)]
  rv_call leads_getAncestor (es := e :: rest) host index with q heap' changes' v10
  have changes := changes_call changes changes' (parts_cons (by region) (.head _) parts_nil)
  have heights := heights.keep (by omega) changes' (by region)
  rw [below] at v10
  have chain' := chain.2.below (h - 1)
  have code' := code .calculateSequenceLocks
  rv_run code'
  refine leads_branch (fun none => absurd none (chain'.live host full)) fun _ => ?_
  rv_run code'
  rv_call leads_medianTimePast (es := rest.below (h - 1)) host index code with
    q' heap'' changes'' w10
  have changes := changes_call changes changes'' (parts_cons (by region) (.head _) parts_nil)
  have heights := heights.keep (by omega) changes'' (by region)
  have code' := code .calculateSequenceLocks
  rv_run code' 198
  rw [headers_below, ← ancestorMedianTimePast] at w10 ⊢
  have time := median_lt (ancestorHeaders rest.length rest.headers (h - 1))
  rw [← ancestorMedianTimePast] at time
  have seconds : relativeLockSeconds x.sequence < 2 ^ 32 := by
    rw [relativeLockSeconds, sequenceLockTimeGranularity, Nat.shiftLeft_eq]
    omega
  generalize ancestorMedianTimePast rest.length rest.headers (h - 1) = t at next time w10 ⊢
  rw [sequence_seconds, time_lock, toInt_ofInt (by omega) (by omega),
    toInt_ofInt (by omega) (by omega)]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine next _ _ ?_
    constructor
    · constructor
      case u9 =>
        simp only [↓readPut]
        rw [max_eq_left yes]
      all_goals rv_fact
    case heights => exact heights.next
    all_goals rv_fact
  · rv_run code' 198
    refine next _ _ ?_
    constructor
    · constructor
      case u9 =>
        simp only [↓readPut]
        rw [max_eq_right (by omega)]
      all_goals rv_fact
    case heights => exact heights.next
    all_goals rv_fact

/-- The function adds the locks of the remaining inputs. -/
theorem rounds {u : Nat → Word} {heap : Memory} (moves : lib.Covers (moveLibrary p))
    (set : Setting p r m b v xs hs e rest) (lt : i < hs.length) (fits : LockFits l)
    (frame : Frame p lib cell r m b v hs i i l u heap) (u12 : u 12 = b) :
    Leads p lib ⟨coreRV64CalculateSequenceLocksBase + 222#64, u, heap⟩
      (Told r m b hs.length (((xs.zip hs).drop i).foldl
        (sequenceLockStep (ancestorMedianTimePast rest.length rest.headers)) l)) := by
  generalize left : hs.length - i = k
  induction k generalizing i l u heap with
  | zero => omega
  | succ k ih =>
    have same := set.same
    have small := set.small
    have few := set.low _ (List.getElem_mem lt)
    have input := set.rows.at (show i < xs.length by omega)
    have fits' : LockFits (sequenceLockStep (ancestorMedianTimePast rest.length rest.headers) l
        (xs[i], hs[i])) := step_fits fits (by omega) fun k => median_lt _
    have inside : i < (xs.zip hs).length := by
      rw [List.length_zip]
      omega
    have after : Rest p lib cell r m b v hs i
        (sequenceLockStep (ancestorMedianTimePast rest.length rest.headers) l (xs[i], hs[i]))
        (Told r m b hs.length (((xs.zip hs).drop i).foldl
          (sequenceLockStep (ancestorMedianTimePast rest.length rest.headers)) l)) := by
      rw [List.drop_eq_getElem_cons inside, List.foldl_cons, List.getElem_zip]
      intro u heap frame
      refine next set lt frame (fun last u heap ending => ?_) fun more u heap frame u12 => ?_
      · rw [List.drop_eq_nil_of_le (by rw [List.length_zip]; omega), List.foldl_nil]
        exact finish set.link set.stack fits' ending
      · exact ih more fits' frame u12 (by omega)
    generalize Told r m b hs.length _ = post at after ⊢
    unfold sequenceLockStep at after
    by_cases off : xs[i].sequence &&& sequenceLockTimeDisableFlag ≠ 0
    · rw [ite_eq_left off] at after
      exact skipped set lt input off frame u12 after
    rw [ite_eq_right off] at after
    by_cases kind : xs[i].sequence &&& sequenceLockTimeTypeFlag = 0
    · rw [ite_eq_right (not_not_intro kind)] at after
      exact byHeight set lt fits input off kind frame u12 after
    · rw [ite_eq_left kind] at after
      exact byTime moves set lt fits input off kind frame u12 after

end BtcLean.Impl.ISA.RV64.Chain.SequenceLoop
