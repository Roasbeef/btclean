import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.LockFits
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.X86.Chain.GetAncestor
import BtcLean.Impl.ISA.X86.Chain.LockWords
import BtcLean.Impl.ISA.X86.Chain.MedianTimePast
import BtcLean.Impl.ISA.X86.Chain.SequenceLoop.Frame
import BtcLean.Impl.ISA.X86.Chain.SequenceLoop.Setting

/-!
  # The loop of `CalculateSequenceLocks` in Core on x86-64

  The function visits the inputs of a transaction and keeps the larger one of
  each lock.

  Checked claims:
  * `rounds`: from any input the function returns the locks of all inputs.
  * `finish`: the return.
-/

namespace BtcLean.Impl.ISA.X86.Chain.SequenceLoop

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {l : Int × Int} {i j n : Nat} {b v : Word} {xs : List TxIn} {hs : List Nat} {rest : Branch}
  {e : Word × BlockHeader}

/-- The function has returned the pair of locks. The upper half of RAX is
padding. -/
abbrev Told (r : Nat → Word) (f : Flags) (m : Memory) (fs b : Word) (n : Nat) (l : Int × Int) :
    State → Prop :=
  Returned saved ⟨coreAMD64CalculateSequenceLocksBase, r, f, m, fs⟩ (touched r b n) fun q _ =>
    (q 0).setWidth 32 = BitVec.ofInt 32 l.1 ∧ q 2 = BitVec.ofInt 64 l.2 ∧ LockFits l

set_option maxRecDepth 65536 in
/-- The return. -/
theorem finish {u : Nat → Word} {g : Flags} {heap : Memory} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4392#64, 4392))
    (top : Shown (reads p) 8 (r 4, 8)) (fits : LockFits l)
    (ending : Ending p fs r m b n l u heap) :
    Leads p lib ⟨coreAMD64CalculateSequenceLocksBase + 333#64, u, g, heap, fs⟩
      (Told r f m fs b n l) := by
  obtain ⟨code, still, u4, u12, u13, df, s15, s14, s13, s12, s5, s3, sg, back, changes⟩ := ending
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .calculateSequenceLocks
  x_run code'
  x_run code'
  x_return
  exact ⟨BitVec.setWidth_setWidth_of_le _ (by decide), trivial, fits⟩

/-- What follows a round. -/
abbrev Rest (p : Permissions) (lib : Library) (fs : Word) (r : Nat → Word) (m : Memory)
    (b v : Word) (hs : List Nat) (i : Nat) (l : Int × Int) (post : State → Prop) : Prop :=
  ∀ u g heap, Frame p fs r m b v hs i (i + 1) l u heap →
    Leads p lib ⟨coreAMD64CalculateSequenceLocksBase + 235#64, u, g, heap, fs⟩ post

set_option maxRecDepth 65536 in
/-- The end of a round. -/
theorem next {u : Nat → Word} {g : Flags} {heap : Memory} {post : State → Prop}
    (set : Setting p r m b v xs hs e rest) (lt : i < hs.length)
    (frame : Frame p fs r m b v hs i (i + 1) l u heap)
    (stop : i + 1 = hs.length → ∀ u g heap, Ending p fs r m b hs.length l u heap →
      Leads p lib ⟨coreAMD64CalculateSequenceLocksBase + 333#64, u, g, heap, fs⟩ post)
    (more : i + 1 < hs.length → ∀ u g heap, Frame p fs r m b v hs (i + 1) (i + 1) l u heap →
      u 10 = b →
      Leads p lib ⟨coreAMD64CalculateSequenceLocksBase + 261#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CalculateSequenceLocksBase + 235#64, u, g, heap, fs⟩ post := by
  obtain ⟨⟨code, still, u4, u12, u13, df, s15, s14, s13, s12, s5, s3, sg, back, changes⟩, index,
    u3, u6, u8, u14, u15, tx, block, heights⟩ := frame
  obtain ⟨-, stack, -, -, -, -, room, -, table, start, tableStack, tableHeights, own, heightsStack,
    same, -, -, -, -, -⟩ := set
  have code' := code .calculateSequenceLocks
  rw [← same] at room
  x_run code' 333 261
  simp only [add_sub_cancel_word, count_rows (k := 13) (i := 5675921253449092805)
    (n := hs.length) (by decide) (by omega)]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · rw [toNat_small (by omega), ← BitVec.ofNat_add, toNat_small (by omega)] at yes
    refine stop (by omega) _ _ _ ?_
    constructor <;> x_fact
  · rw [toNat_small (by omega), ← BitVec.ofNat_add, toNat_small (by omega)] at no
    x_run code' 261
    refine more (by omega) _ _ _ ?_ ?_
    · constructor
      · constructor <;> x_fact
      case u3 =>
        simp only [↓readPut]
        exact (BitVec.ofNat_add ..).symm
      all_goals x_fact
    · x_fact

set_option maxRecDepth 65536 in
/-- An input without a relative lock. The function overwrites its height. -/
theorem skipped {u : Nat → Word} {g : Flags} {heap : Memory} {post : State → Prop} {x : TxIn}
    (host : Host p lib fs) (set : Setting p r m b v xs hs e rest) (lt : i < hs.length)
    (input : InputAt (user p) (v + BitVec.ofNat 64 (104 * i)) x m)
    (off : x.sequence &&& sequenceLockTimeDisableFlag ≠ 0)
    (frame : Frame p fs r m b v hs i i l u heap) (u10 : u 10 = b)
    (rest : Rest p lib fs r m b v hs i l post) :
    Leads p lib ⟨coreAMD64CalculateSequenceLocksBase + 261#64, u, g, heap, fs⟩ post := by
  obtain ⟨⟨code, still, u4, u12, u13, df, s15, s14, s13, s12, s5, s3, sg, back, changes⟩, index,
    u3, u6, u8, u14, u15, tx, block, heights⟩ := frame
  obtain ⟨-, stack, -, header, first, last, room, -, table, start, tableStack, tableHeights, own,
    heightsStack, same, -, -, -, -, -⟩ := set
  obtain ⟨inputUser, -, -, -, sequence⟩ := input
  obtain ⟨shown, fixed⟩ := inputUser.user
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  rw [← same] at last room
  have code' := code .calculateSequenceLocks
  have slot : Owned (reads p) (writes p) 4 (BitVec.ofNat 64 i <<< 2 + b, 4) :=
    height_owned (p := user p) own lt (by omega)
  have height := heights i (le_refl _) lt
  have part := height_part (b := b) lt (by omega)
  have gap := heightsStack.mono_right part
  x_run code' 235
  refine leads_branch (fun _ => ?_) fun no => absurd ((sign_disabled _).mpr off) no
  rw [BitVec.add_comm b]
  x_run code' 235
  have changes := changes_store changes part (.tail _ (.head _)) 0#64
  refine rest _ _ _ ?_
  constructor
  · constructor <;> x_fact
  case heights => exact heights.store (by omega) _
  all_goals x_fact

set_option maxRecDepth 65536 in
/-- An input with a lock by height. -/
theorem byHeight {u : Nat → Word} {g : Flags} {heap : Memory} {post : State → Prop} {x : TxIn}
    (host : Host p lib fs) (set : Setting p r m b v xs hs e rest) (lt : i < hs.length)
    (fits : LockFits l) (input : InputAt (user p) (v + BitVec.ofNat 64 (104 * i)) x m)
    (on : ¬x.sequence &&& sequenceLockTimeDisableFlag ≠ 0)
    (kind : x.sequence &&& sequenceLockTimeTypeFlag = 0)
    (frame : Frame p fs r m b v hs i i l u heap) (u10 : u 10 = b)
    (rest : Rest p lib fs r m b v hs i
      (max l.1 ((hs[i] : Int) + (relativeLockValue x.sequence : Int) - 1), l.2) post) :
    Leads p lib ⟨coreAMD64CalculateSequenceLocksBase + 261#64, u, g, heap, fs⟩ post := by
  obtain ⟨⟨code, still, u4, u12, u13, df, s15, s14, s13, s12, s5, s3, sg, back, changes⟩, index,
    u3, u6, u8, u14, u15, tx, block, heights⟩ := frame
  have few := set.low _ (List.getElem_mem lt)
  have small := set.small
  obtain ⟨-, stack, -, header, first, last, room, -, table, start, tableStack, tableHeights, own,
    heightsStack, same, -, -, -, -, -⟩ := set
  obtain ⟨inputUser, -, -, -, sequence⟩ := input
  obtain ⟨shown, fixed⟩ := inputUser.user
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  rw [← same] at last room
  have code' := code .calculateSequenceLocks
  have slot : Owned (reads p) (writes p) 4 (BitVec.ofNat 64 i <<< 2 + b, 4) :=
    height_owned (p := user p) own lt (by omega)
  have height := heights i (le_refl _) lt
  have value := relative_lt x.sequence
  have low := fits.height
  generalize hs[i] = h at few height rest
  x_run code' 312
  refine leads_branch (fun yes => absurd ((sign_disabled _).mp yes) on) fun _ => ?_
  rw [BitVec.add_comm b]
  x_run code' 235 160
  refine leads_branch (fun _ => ?_) fun no => absurd ((bit_by_height _).mpr kind) no
  x_run code' 235
  rw [height_word (by omega), toInt_ofInt32 (by omega) (by omega),
    toInt_ofInt32 (by omega) (by omega)]
  refine rest _ _ _ ?_
  constructor
  · constructor
    case u13 =>
      simp only [↓readPut]
      split_ifs with less
      · rw [max_eq_right (Int.le_of_lt less)]
      · rw [max_eq_left (Int.not_lt.mp less)]
    all_goals x_fact
  case heights => exact heights.next
  all_goals x_fact

set_option maxRecDepth 65536 in
/-- An input with a lock by time. -/
theorem byTime {u : Nat → Word} {g : Flags} {heap : Memory} {post : State → Prop} {x : TxIn}
    (host : Host p lib fs) (set : Setting p r m b v xs hs e rest) (lt : i < hs.length)
    (fits : LockFits l) (input : InputAt (user p) (v + BitVec.ofNat 64 (104 * i)) x m)
    (on : ¬x.sequence &&& sequenceLockTimeDisableFlag ≠ 0)
    (kind : ¬x.sequence &&& sequenceLockTimeTypeFlag = 0)
    (frame : Frame p fs r m b v hs i i l u heap) (u10 : u 10 = b)
    (next : Rest p lib fs r m b v hs i
      (l.1, max l.2 ((ancestorMedianTimePast rest.length rest.headers (hs[i] - 1) : Int) +
        (relativeLockSeconds x.sequence : Int) - 1)) post) :
    Leads p lib ⟨coreAMD64CalculateSequenceLocksBase + 261#64, u, g, heap, fs⟩ post := by
  obtain ⟨⟨code, still, u4, u12, u13, df, s15, s14, s13, s12, s5, s3, sg, back, changes⟩, index,
    u3, u6, u8, u14, u15, tx, block, heights⟩ := frame
  have few := set.low _ (List.getElem_mem lt)
  have small := set.small
  obtain ⟨-, stack, -, header, first, last, room, -, table, start, tableStack, tableHeights, own,
    heightsStack, same, chain, tip, some, -, -⟩ := set
  obtain ⟨inputUser, -, -, -, sequence⟩ := input
  obtain ⟨shown, fixed⟩ := inputUser.user
  obtain ⟨headShown, headFixed⟩ := header.user
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  rw [← same] at last room
  have code' := code .calculateSequenceLocks
  have slot : Owned (reads p) (writes p) 4 (BitVec.ofNat 64 i <<< 2 + b, 4) :=
    height_owned (p := user p) own lt (by omega)
  have height := heights i (le_refl _) lt
  have value := relative_lt x.sequence
  have low := fits.time
  have pos := List.length_pos_iff.mpr some
  generalize hs[i] = h at few height next
  have below : (Branch.below (e :: rest) (h - 1)) = rest.below (h - 1) := below_cons (by omega)
  have chain := chain.frozen still
  have tip' : e.1 = Branch.tip (e :: rest) := rfl
  have lt' : h - 1 < (e :: rest).length := by rw [List.length_cons]; omega
  have full : rest.below (h - 1) ≠ [] := by
    refine List.length_pos_iff.mp ?_
    rw [length_below (by omega)]
    omega
  x_run code' 312
  refine leads_branch (fun yes => absurd ((sign_disabled _).mp yes) on) fun _ => ?_
  rw [BitVec.add_comm b]
  x_run code' 297 160
  refine leads_branch (fun yes => absurd ((bit_by_height _).mp yes) kind) fun _ => ?_
  x_run code'
  rw [below_word (by omega)]
  x_call leads_getAncestor host index (es := e :: rest) (h := h - 1) with q heap' changes' v0
  have heights := (heights.keep (r := (r 4 - 128#64, 8)) (by omega) (by region)
    (by region)).keep (by omega) changes' (by region)
  have changes : Changes (touched r b hs.length) m heap' := by region
  rw [below] at v0
  have chain' := chain.2.below (h - 1)
  have code' := code .calculateSequenceLocks
  x_run code'
  have live : (rest.below (h - 1)).tip ≠ 0#64 := by
    generalize rest.below (h - 1) = es at chain' full
    cases es with
    | nil => exact absurd rfl full
    | cons d es => exact host.live (a := d.1) (by have := chain'.1.links.user.1; region)
  refine leads_branch (fun none => absurd none live) fun _ => ?_
  x_run code'
  x_call leads_medianTimePast host index code (es := rest.below (h - 1)) with q' heap'' changes'' w0
  have heights := (heights.keep (r := (r 4 - 128#64, 8)) (by omega) (by region)
    (by region)).keep (by omega) changes'' (by region)
  have changes : Changes (touched r b hs.length) m heap'' := by region
  have code' := code .calculateSequenceLocks
  x_run code' 235
  rw [headers_below, ← ancestorMedianTimePast] at w0 ⊢
  have time := median_lt (ancestorHeaders rest.length rest.headers (h - 1))
  rw [← ancestorMedianTimePast] at time
  have seconds : relativeLockSeconds x.sequence < 2 ^ 32 := by
    rw [relativeLockSeconds, sequenceLockTimeGranularity, Nat.shiftLeft_eq]
    omega
  generalize ancestorMedianTimePast rest.length rest.headers (h - 1) = t at next time w0 ⊢
  rw [seconds_word, time_lock, toInt_ofInt (by omega) (by omega),
    toInt_ofInt (by omega) (by omega)]
  refine next _ _ _ ?_
  constructor
  · constructor
    case u12 =>
      simp only [↓readPut]
      split_ifs with less
      · rw [max_eq_right (Int.le_of_lt less)]
      · rw [max_eq_left (Int.not_lt.mp less)]
    all_goals x_fact
  case heights => exact heights.next
  all_goals x_fact

/-- The function adds the locks of the remaining inputs. -/
theorem rounds {u : Nat → Word} {g : Flags} {heap : Memory} (host : Host p lib fs)
    (set : Setting p r m b v xs hs e rest) (lt : i < hs.length) (fits : LockFits l)
    (frame : Frame p fs r m b v hs i i l u heap) (u10 : u 10 = b) :
    Leads p lib ⟨coreAMD64CalculateSequenceLocksBase + 261#64, u, g, heap, fs⟩
      (Told r f m fs b hs.length (((xs.zip hs).drop i).foldl
        (sequenceLockStep (ancestorMedianTimePast rest.length rest.headers)) l)) := by
  generalize left : hs.length - i = k
  induction k generalizing i l u g heap with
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
    have after : Rest p lib fs r m b v hs i
        (sequenceLockStep (ancestorMedianTimePast rest.length rest.headers) l (xs[i], hs[i]))
        (Told r f m fs b hs.length (((xs.zip hs).drop i).foldl
          (sequenceLockStep (ancestorMedianTimePast rest.length rest.headers)) l)) := by
      rw [List.drop_eq_getElem_cons inside, List.foldl_cons, List.getElem_zip]
      intro u g heap frame
      refine next set lt frame (fun last u g heap ending => ?_) fun more u g heap frame u10 => ?_
      · rw [List.drop_eq_nil_of_le (by rw [List.length_zip]; omega), List.foldl_nil]
        exact finish host set.link set.stack set.top fits' ending
      · exact ih more fits' frame u10 (by omega)
    generalize Told r f m fs b hs.length _ = post at after ⊢
    unfold sequenceLockStep at after
    by_cases off : xs[i].sequence &&& sequenceLockTimeDisableFlag ≠ 0
    · rw [ite_eq_left off] at after
      exact skipped host set lt input off frame u10 after
    rw [ite_eq_right off] at after
    by_cases kind : xs[i].sequence &&& sequenceLockTimeTypeFlag = 0
    · rw [ite_eq_right (not_not_intro kind)] at after
      exact byHeight host set lt fits input off kind frame u10 after
    · rw [ite_eq_left kind] at after
      exact byTime host set lt fits input off kind frame u10 after

end BtcLean.Impl.ISA.X86.Chain.SequenceLoop
