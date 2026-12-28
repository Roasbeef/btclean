import BtcLean.Impl.ISA.RV64.GoRipemd160.BlockCall
import BtcLean.Impl.ISA.RV64.GoRipemd160.BlockPass
import BtcLean.Impl.ISA.RV64.GoRipemd160.BlockStage
import BtcLean.Impl.ISA.RV64.GoRipemd160.BlockWords

/-!
  # btcd's RIPEMD-160 block function on RV64

  Checked claims:

  * `leads_block`: the function returns with the chaining words after all full
    blocks of its input, and it returns the number of their bytes
  * it only writes to the chaining words and to its frame
-/

namespace BtcLean.Impl.ISA.RV64.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word State Memory readLE)
open BtcLean.Impl.ISA.RV64.Reflect
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.Sha (slice slice_add slice_changes slice_length)
open BtcLean.Impl.ISA.Core.ShortHash (block block_size chaining chaining_changes chaining_get
  rounds_append rounds_one)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {n c i : Nat}

set_option maxRecDepth 65536

/-- The chaining words after the blocks. -/
abbrev Compressed (m : Memory) (r : Nat → Word) (n : Nat) : State → Prop :=
  GoReturned ⟨2842992#64, r, m⟩ [(r 2 - 72#64, 72), (r 2 + 8#64, 32), (r 10, 20)] fun q out =>
    q 10 = BitVec.ofNat 64 (64 * (n / 64)) ∧ chaining out (r 10) =
      ShortHash.ripemd160.rounds (chaining m (r 10)) (slice m (r 11) (64 * (n / 64)))

/-- After the last block, the function returns the number of bytes. -/
private theorem closing (call : BlockCall p m r n c) (stage : BlockStage p m r n c (n / 64)
    u heap) : Leads p lib ⟨2844538#64, u, heap⟩ (Compressed m r n) := by
  obtain ⟨link, stack, args, guard, room, count, cap, fits, small, state, chunk,
    apart, spare⟩ := call
  obtain ⟨data, u2, u5, u6, u10, -, u12, u13, u27, ra, words, changes⟩ := stage
  have code := leave_loaded data.code
  rv_run code
  rv_go_return
  exact ⟨trivial, words⟩

/-- One block. -/
private theorem step (call : BlockCall p m r n c) (lt : 64 * i + 64 ≤ n)
    (stage : BlockStage p m r n c i u heap) {post : State → Prop}
    (next : ∀ q out, BlockStage p m r n c (i + 1) q out → Leads p lib ⟨2843192#64, q, out⟩ post) :
    Leads p lib ⟨2843192#64, u, heap⟩ post := by
  obtain ⟨link, stack, args, guard, room, count, cap, fits, small, state, chunk,
    apart, spare⟩ := call
  obtain ⟨data, u2, u5, u6, u10, u11, u12, u13, u27, ra, words, changes⟩ := stage
  replace u11 := u11 (by omega)
  have enter := enter_loaded data.code
  rv_run enter
  rw [toInt_small (by omega)]
  refine leads_branch (fun h => absurd h (by omega)) fun _ => ?_
  rv_run enter 262
  have enough : 64 ≤ n - 64 * i := by omega
  have area : r 2 - 72#64 + 8#64 = r 2 - 64#64 := by bv_decide
  have low : ∀ k < 5, (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put
      (Btcd.RiscV.put u 15 (readLE heap (r 10 + 16#64) 4)) 14 (readLE heap (r 10 + 12#64) 4))
      9 (readLE heap (r 10 + 8#64) 4)) 8 (readLE heap (r 10 + 4#64) 4)) 7 (readLE heap (r 10) 4)
      (word k)).truncate 32 = (chaining heap (r 10))[k]!.toBitVec := by
    intro k five
    rw [chaining_get _ _ five]
    interval_cases k <;> simp only [GoRipemd160.word, Tokenizer.word, Nat.reduceMul,
      Nat.reduceAdd, BitVec.add_zero] <;> rfl
  generalize same : Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put
    (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put u 17 _) 16 _) 15 _) 14 _) 9 _) 8 _) 7 _ = v
  have v2 : v 2 = r 2 - 72#64 := by rw [← same]; exact u2
  have v5 : v 5 = r 2 - 64#64 := by rw [← same]; exact u5
  have v6 : v 6 = BitVec.ofNat 64 (64 * i) := by rw [← same]; exact u6
  have v10 : v 10 = r 10 := by rw [← same]; exact u10
  have v11 : v 11 = r 11 + BitVec.ofNat 64 (64 * i) := by rw [← same]; exact u11
  have v12 : v 12 = BitVec.ofNat 64 (n - 64 * i) := by rw [← same]; exact u12
  have v13 : v 13 = BitVec.ofNat 64 (c - 64 * i) := by rw [← same]; exact u13
  have v16 : v 16 = 0#64 := by rw [← same]; rfl
  have v17 : v 17 = 0#64 := by rw [← same]; rfl
  have v27 : v 27 = r 27 := by rw [← same]; exact u27
  replace low : ∀ k < 5, (v (word k)).truncate 32 = (chaining heap (r 10))[k]!.toBitVec := by
    intro k five
    rw [← low k five, ← same]
    interval_cases k <;> rfl
  clear same
  refine (leads_words (n := n - 64 * i) data.code ?_ ?_ ?_ ?_ v12 enough (by omega) v16 v17).bind
    fun ⟨pc, q, h₂⟩ ⟨at_, limit, regs, keep, loaded⟩ => ?_
  · rw [v2, area]
    region
  · rw [v11]
    exact ⟨Nat.mod_one _, by dsimp only; region⟩
  · rw [v2, v11, area]
    region
  · rw [v2, v5, area]
  dsimp only at at_ limit regs keep loaded
  subst at_
  simp only [wordRegs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at regs
  obtain ⟨-, q2, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q27⟩ := regs
  rw [v2] at q2 keep loaded
  rw [area] at keep loaded
  rw [v5] at q5
  rw [v10] at q10
  have state₂ : chaining h₂ (r 10) = chaining heap (r 10) :=
    chaining_changes keep (by region)
  have ready : Ready p h₂ q (block (ShortHash.ripemd160.words (slice heap (v 11) 64)) 0) := by
    refine ⟨data.frozen (Frozen.changes keep (List.forall_mem_singleton.mpr
      (by dsimp only; region))), ?_, ?_, ?_, ?_, limit, ?_, block_size _ _, ?_⟩
    · rw [q2, area]
      region
    · rw [q10]
      region
    · rw [q2, q10, area]
      region
    · rw [q2, q5, area]
    · intro k five
      rw [q10, state₂, ← low k five]
      interval_cases k
      · exact congrArg _ q7
      · exact congrArg _ q8
      · exact congrArg _ q9
      · exact congrArg _ q14
      · exact congrArg _ q15
    · rw [q2, area]
      exact loaded
  refine (leads_pass ready).bind fun ⟨pc, w, h₃⟩ ⟨at_, keep₂, regs, state₃⟩ => ?_
  dsimp only at at_ keep₂ regs state₃
  subst at_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at regs
  obtain ⟨w2, w5, w6, w10, w11, w12, w13, w27⟩ := regs
  rw [q2] at w2
  rw [q5] at w5
  rw [q6, v6] at w6
  rw [q10] at w10 keep₂ state₃
  rw [q11, v11] at w11
  rw [q12, v12] at w12
  rw [q13, v13] at w13
  rw [q27, v27] at w27
  have data := (data.frozen (Frozen.changes keep (List.forall_mem_singleton.mpr
    (by dsimp only; region)))).frozen (Frozen.changes keep₂ (List.forall_mem_singleton.mpr
    (by dsimp only; region)))
  have enter := enter_loaded data.code
  have input : slice heap (v 11) 64 = slice m (r 11 + BitVec.ofNat 64 (64 * i)) 64 := by
    rw [v11]
    exact slice_changes changes (by region)
  replace state₃ : chaining h₃ (r 10) = ShortHash.ripemd160.rounds (chaining m (r 10))
      (slice m (r 11) (64 * (i + 1))) := by
    rw [state₃, state₂, words, input, Nat.mul_succ, slice_add, rounds_append _ _ _ _ (by
      rw [slice_length]; omega), rounds_one]
  rv_run enter 200
  rw [count_lower (x := 18446744073709551552#64) (w := 64) (by decide) (by omega),
    count_lower (x := 18446744073709551552#64) (w := 64) (by decide) (by omega)]
  refine next _ _ ⟨data, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, state₃, ?_⟩
  all_goals try rv_fact
  · intro more
    have ahead : (0#64 - BitVec.ofNat 64 (c - 64 * i - 64)).sshiftRight 63 = BitVec.allOnes 64 :=
      (count_mask (a := 0) (by decide) (by omega)).trans (ite_eq_left (by omega))
    rw [ahead, BitVec.allOnes_and, Nat.mul_succ, BitVec.ofNat_add]
  · rw [Nat.sub_sub, Nat.mul_succ]
  · rw [Nat.sub_sub, Nat.mul_succ]

/-- The loop over the blocks. -/
private theorem loop (call : BlockCall p m r n c) : ∀ left i u heap, i + left = n / 64 →
    BlockStage p m r n c i u heap →
    Leads p lib ⟨2843192#64, u, heap⟩ (Compressed m r n) := by
  intro left
  induction left with
  | zero =>
    intro i u heap done stage
    obtain rfl : i = n / 64 := done
    have enter := enter_loaded stage.data.code
    have u12 := stage.left
    have small := call.small
    have fits := call.fits
    rv_run enter
    rw [toInt_small (by omega)]
    refine leads_branch (fun _ => ?_) fun h => absurd h (by omega)
    exact closing call { stage with }
  | succ left ih =>
    intro i u heap done stage
    exact step call (by omega) stage fun q out => ih (i + 1) q out (by omega)

/-- The block function compresses the full blocks of its input into the chaining words. -/
theorem leads_block (data : BlockData p m) (call : BlockCall p m r n c) :
    Leads p lib ⟨2842992#64, r, m⟩ (Compressed m r n) := by
  have start {u heap} := loop (lib := lib) call (n / 64) 0 u heap (Nat.zero_add _)
  obtain ⟨link, stack, args, guard, room, count, cap, fits, small, state, chunk,
    apart, spare⟩ := call
  have enter := enter_loaded data.code
  rv_run enter
  refine leads_branch (fun _ => ?_) fun no => absurd (room.small (by decide)) no
  rv_run enter 200
  refine start ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rv_fact
  · exact fun _ => trivial
  · rw [Nat.sub_zero]
  · rw [Nat.sub_zero]
  · rw [slice_none]
    exact chaining_changes (qs := [(r 2 - 72#64, 72), (r 2 + 8#64, 32)]) (by region) (by region)

end BtcLean.Impl.ISA.RV64.GoRipemd160
