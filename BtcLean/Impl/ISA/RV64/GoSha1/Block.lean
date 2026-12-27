import BtcLean.Impl.ISA.RV64.GoSha1.BlockCall
import BtcLean.Impl.ISA.RV64.GoSha1.BlockStage
import BtcLean.Impl.ISA.RV64.Reflect.CodePart
import BtcLean.Impl.ISA.RV64.WideCounts
import BtcLean.Impl.ISA.RV64.WideGo
import BtcLean.Impl.ISA.RV64.WideServices
import Mathlib.Tactic.IntervalCases

/-!
  # btcd's SHA-1 block function on RV64

  Checked claims:

  * `leads_block`: the function returns with the chaining words after all
    blocks of the message
  * it only writes to the chaining words and to its frame
-/

namespace BtcLean.Impl.ISA.RV64.GoSha1

open BtcLean.Impl.Btcd.RiscV (Word State Memory readLE)
open BtcLean.Impl.ISA.RV64.Reflect
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.Sha (slice slice_add slice_changes slice_length)
open BtcLean.Impl.ISA.Core.ShortHash (chaining chaining_changes chaining_get rounds_append
  rounds_size)
open Wide

/-- The first instructions of the block function and the end of its loop. -/
def enterCode : CodeImage where
  base := 0x14d678
  bytes := #[
    0x03, 0xb3, 0x0d, 0x01, 0x63, 0x6e, 0x23, 0x00, 0x2a, 0xe4, 0x2e, 0xe8, 0x32, 0xec, 0x36, 0xf0,
    0xef, 0x22, 0x93, 0xbf, 0x22, 0x65, 0xc2, 0x65, 0x62, 0x66, 0x82, 0x76, 0x6f, 0xf0, 0x5f, 0xfe,
    0x23, 0x3c, 0x11, 0xfa, 0x13, 0x01, 0x81, 0xfb, 0x06, 0xe0, 0xae, 0xec, 0x93, 0x02, 0x81, 0x00,
    0x23, 0xa0, 0x02, 0x00, 0x23, 0xa2, 0x02, 0x00, 0x23, 0xa4, 0x02, 0x00, 0x23, 0xa6, 0x02, 0x00,
    0x23, 0xa8, 0x02, 0x00, 0x23, 0xaa, 0x02, 0x00, 0x23, 0xac, 0x02, 0x00, 0x23, 0xae, 0x02, 0x00,
    0x23, 0xa0, 0x02, 0x02, 0x23, 0xa2, 0x02, 0x02, 0x23, 0xa4, 0x02, 0x02, 0x23, 0xa6, 0x02, 0x02,
    0x23, 0xa8, 0x02, 0x02, 0x23, 0xaa, 0x02, 0x02, 0x23, 0xac, 0x02, 0x02, 0x23, 0xae, 0x02, 0x02,
    0x03, 0x63, 0x05, 0x00, 0x83, 0x63, 0x45, 0x00, 0x03, 0x64, 0x85, 0x00, 0x83, 0x64, 0xc5, 0x00,
    0x03, 0x67, 0x05, 0x01, 0x6f, 0x00, 0x40, 0x02, 0x93, 0x86, 0x06, 0xfc, 0xb3, 0x0a, 0xd0, 0x40,
    0x93, 0xda, 0xfa, 0x43, 0x93, 0xfa, 0x0a, 0x04, 0x4a, 0x93, 0xce, 0x93, 0x46, 0x94, 0xbe, 0x94,
    0x52, 0x97, 0xd6, 0x95, 0x13, 0x06, 0x06, 0xfc, 0x93, 0x07, 0x00, 0x04, 0x63, 0x45, 0xf6, 0x34]

/-- The last instructions of the block function. -/
def leaveCode : CodeImage where
  base := 0x14da6e
  bytes := #[
    0x23, 0x20, 0x65, 0x00, 0x23, 0x22, 0x75, 0x00, 0x00, 0xc5, 0x44, 0xc5, 0x18, 0xc9, 0x82, 0x60,
    0x13, 0x01, 0x81, 0x04, 0x67, 0x80, 0x00, 0x00]

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word}
  {d s : Word} {n c i : Nat}

set_option maxRecDepth 65536

private theorem enter_loaded (code : blockCode.Loaded p m) : Loaded p enterCode m :=
  code.part enterCode 0 (by decide) (by rfl) (by decide) (by decide +kernel)

private theorem leave_loaded (code : blockCode.Loaded p m) : Loaded p leaveCode m :=
  code.part leaveCode 0x3f6 (by decide) (by rfl) (by decide) (by decide +kernel)

private theorem chaining_size (m : Memory) (d : Word) : (chaining m d).size = 5 := by
  simp [chaining]

/-- The chaining words after the blocks. -/
abbrev Compressed (m : Memory) (r : Nat → Word) (n : Nat) : State → Prop :=
  GoReturned ⟨1365624#64, r, m⟩ [(r 2 - 72#64, 72), (r 2 + 8#64, 32), (r 10, 20)] fun _ out =>
    chaining out (r 10) =
      ShortHash.sha1.rounds (chaining m (r 10)) (slice m (r 11) (64 * n))

/-- After the last block, the function stores the chaining words and returns. -/
private theorem closing (call : BlockCall p m r n c) (stage : BlockStage p m r (r 10) (r 11) n c n
    u heap) : Leads p lib ⟨1366638#64, u, heap⟩ (Compressed m r n) := by
  obtain ⟨link, stack, args, guard, room, count, cap, fits, small, state, chunk,
    apart, spare⟩ := call
  obtain ⟨code, u2, u5, u10, -, u12, u13, u27, ra, words, changes⟩ := stage
  have code := leave_loaded code
  rv_run code
  rv_go_return
  have size := rounds_size .sha1 (chaining_size m (r 10)) (slice m (r 11) (64 * n))
  refine Array.ext (by rw [size, chaining_size]) fun k lt lt' => ?_
  have five : k < 5 := lt'.trans_eq size
  have word := words k five
  rw [getElem!_pos _ k lt'] at word
  simp only [chaining, Array.getElem_ofFn]
  refine UInt32.toBitVec_inj.mp (Eq.trans ?_ word)
  interval_cases k <;>
  · change BitVec.truncate 32 (readLE _ _ 4) = BitVec.truncate 32 (u _)
    simp only [GoSha1.word, Tokenizer.word, Nat.reduceMul, Nat.reduceAdd]
    rv_simp

/-- One block. -/
private theorem step (call : BlockCall p m r n c) (lt : i < n)
    (stage : BlockStage p m r (r 10) (r 11) n c i u heap) {post : State → Prop}
    (next : ∀ q out, BlockStage p m r (r 10) (r 11) n c (i + 1) q out →
      Leads p lib ⟨1365792#64, q, out⟩ post) :
    Leads p lib ⟨1365792#64, u, heap⟩ post := by
  obtain ⟨link, stack, args, guard, room, count, cap, fits, small, state, chunk,
    apart, spare⟩ := call
  obtain ⟨code, u2, u5, u10, u11, u12, u13, u27, ra, words, changes⟩ := stage
  replace u11 := u11 lt
  have enter := enter_loaded code
  rv_run enter
  rw [toInt_small (by omega)]
  refine leads_branch (fun h => absurd h (by omega)) fun _ => ?_
  have size := rounds_size .sha1 (chaining_size m (r 10)) (slice m (r 11) (64 * i))
  refine (leads_pass (r := Btcd.RiscV.put u 15 64#64) code ?_ ?_ ?_ ?_ size ?_).bind
    fun ⟨pc, q, out⟩ ⟨at_, keep, regs, sums⟩ => ?_
  · change Owned _ _ 8 (u 2 + 8#64, 64)
    rw [u2]
    region
  · change Shown _ 1 (u 11, 64)
    rw [u11]
    exact ⟨Nat.mod_one _, by dsimp only; region⟩
  · change Apart (u 2 + 8#64, 64) (u 11, 64)
    rw [u2, u11]
    region
  · change u 5 = u 2 + 8#64
    rw [u5, u2]
    rv_fact
  · intro k five
    rw [← words k five]
    interval_cases k <;> rfl
  dsimp only at at_ keep regs sums
  subst at_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at regs
  obtain ⟨q2, q5, q10, q11, q12, q13, q27⟩ := regs
  replace q2 : q 2 = r 2 - 72#64 := q2.trans u2
  replace q5 : q 5 = r 2 - 64#64 := q5.trans u5
  replace q10 : q 10 = r 10 := q10.trans u10
  replace q11 : q 11 = r 11 + BitVec.ofNat 64 (64 * i) := q11.trans u11
  replace q12 : q 12 = BitVec.ofNat 64 (64 * (n - i)) := q12.trans u12
  replace q13 : q 13 = BitVec.ofNat 64 (c - 64 * i) := q13.trans u13
  replace q27 : q 27 = r 27 := q27.trans u27
  replace keep : Changes [(r 2 - 64#64, 64)] heap out := by
    refine Eq.mp ?_ keep
    change Changes [(u 2 + 8#64, 64)] heap out = _
    rw [u2, show r 2 - 72#64 + 8#64 = r 2 - 64#64 by bv_decide]
  replace sums : ∀ k < 5, (ShortHash.sha1.rounds (chaining m (r 10))
      (slice m (r 11) (64 * (i + 1))))[k]!.toBitVec =
        BitVec.truncate 32 (q (saved k)) + BitVec.truncate 32 (q (word k)) := by
    intro k five
    rw [← sums k five, Nat.mul_succ, slice_add, rounds_append _ _ _ _ (by
      rw [slice_length]; omega)]
    congr 3
    change _ = slice heap (u 11) 64
    rw [u11]
    exact (slice_changes (qs := [(r 2 - 72#64, 72), (r 2 + 8#64, 32)]) (by region)
      (by region)).symm
  have code : blockCode.Loaded p out := code.frozen (Frozen.changes keep
    (List.forall_mem_singleton.mpr (by dsimp only; region)))
  replace enter := enter_loaded code
  rv_run enter 168
  rw [count_lower (x := 18446744073709551552#64) (w := 64) (by decide) (by omega),
    count_lower (x := 18446744073709551552#64) (w := 64) (by decide) (by omega)]
  refine next _ _ ⟨code, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rv_fact
  · intro more
    have ahead : (0#64 - BitVec.ofNat 64 (c - 64 * i - 64)).sshiftRight 63 = BitVec.allOnes 64 :=
      (count_mask (a := 0) (by decide) (by omega)).trans (ite_eq_left (by omega))
    rw [ahead, BitVec.allOnes_and, Nat.mul_succ, BitVec.ofNat_add]
  · congr 1
    omega
  · rw [Nat.sub_sub, Nat.mul_succ]
  · intro k five
    rw [sums k five]
    interval_cases k <;>
      exact (BitVec.setWidth_add (w := 64) (i := 32) _ _ (by decide)).trans (BitVec.add_comm _ _)

/-- The loop over the blocks. -/
private theorem loop (call : BlockCall p m r n c) : ∀ left i u heap, i + left = n →
    BlockStage p m r (r 10) (r 11) n c i u heap →
    Leads p lib ⟨1365792#64, u, heap⟩ (Compressed m r n) := by
  intro left
  induction left with
  | zero =>
    intro i u heap done stage
    obtain rfl : i = n := done
    have enter := enter_loaded stage.code
    have u12 := stage.left
    rw [Nat.sub_self] at u12
    rv_run enter
    refine closing call { stage with words := fun k five => ?_ }
    rw [← stage.words k five]
    interval_cases k <;> rfl
  | succ left ih =>
    intro i u heap done stage
    exact step call (by omega) stage fun q out => ih (i + 1) q out (by omega)

/-- The block function compresses the blocks of the message into the chaining words. -/
theorem leads_block (code : blockCode.Loaded p m) (call : BlockCall p m r n c) :
    Leads p lib ⟨1365624#64, r, m⟩ (Compressed m r n) := by
  have start {u heap} := loop (lib := lib) call n 0 u heap (Nat.zero_add n)
  obtain ⟨link, stack, args, guard, room, count, cap, fits, small, state, chunk,
    apart, spare⟩ := call
  have enter := enter_loaded code
  rv_run enter
  refine leads_branch (fun _ => ?_) fun no => absurd (room.small (by decide)) no
  rv_run enter 168
  refine start ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rv_fact
  · exact fun _ => trivial
  · rw [Nat.sub_zero]
  · rw [Nat.sub_zero]
  · intro k five
    have none (s : Array UInt32) : ShortHash.sha1.rounds s [] = s := rfl
    rw [slice_none, none, chaining_get _ _ five]
    interval_cases k <;> simp only [GoSha1.word, Tokenizer.word, Nat.reduceMul, Nat.reduceAdd] <;>
      rv_simp

end BtcLean.Impl.ISA.RV64.GoSha1
