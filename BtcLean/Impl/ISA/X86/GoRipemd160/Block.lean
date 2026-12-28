import BtcLean.Impl.ISA.X86.GoBlock.Advance
import BtcLean.Impl.ISA.X86.GoRipemd160.BlockCall
import BtcLean.Impl.ISA.X86.GoRipemd160.BlockPass
import BtcLean.Impl.ISA.X86.GoRipemd160.BlockStage
import BtcLean.Impl.ISA.X86.GoRipemd160.BlockWords
import Mathlib.Tactic.IntervalCases

/-!
  # btcd's RIPEMD-160 block function on x86-64

  Checked claims:

  * `leads_block`: the function returns with the chaining words after all full
    blocks of its input, and it returns the number of their bytes
  * it only writes to the chaining words, to its frame and to the argument
    slots of the caller
-/

namespace BtcLean.Impl.ISA.X86.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.Sha (slice slice_add slice_changes slice_length)
open BtcLean.Impl.ISA.Core.ShortHash (block block_size chaining chaining_changes chaining_get
  rounds_append rounds_one)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen count_lower slice_none)
open BtcLean.Impl.ISA.Symbolic
open GoBlock (step_left)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {f g : Flags}
  {fs : Word} {n c i : Nat}

set_option maxRecDepth 65536

/-- The chaining words after the blocks. -/
abbrev Compressed (m : Memory) (r : Nat → Word) (f : Flags) (fs : Word) (n : Nat) :
    State → Prop :=
  Returned savedGo ⟨0x777b40#64, r, f, m, fs⟩ [(r 4 - 144#64, 144), (r 4 + 8#64, 32), (r 0, 20)]
    fun q out => q 0 = BitVec.ofNat 64 (64 * (n / 64)) ∧ chaining out (r 0) =
      ShortHash.ripemd160.rounds (chaining m (r 0)) (slice m (r 3) (64 * (n / 64)))

/-- After the last block, the function returns the number of bytes. -/
private theorem closing (call : BlockCall p m r n c) (stage : BlockStage p m r n c (n / 64)
    u heap) : Leads p lib ⟨0x77816e#64, u, g, heap, fs⟩ (Compressed m r f fs n) := by
  obtain ⟨link, -, stack, top, args, guard, room, count, cap, fits, small, state, chunk, one, two,
    gap⟩ := call
  obtain ⟨data, u4, u0, u2, -, -, -, kept, df, base, spill, words, changes⟩ := stage
  have code := leave_loaded data.code
  have slot : readLE heap (r 4) 8 = readLE m (r 4) 8 := by
    x_fact
  x_run code
  x_return
  exact ⟨trivial, words⟩

/-- One block. -/
private theorem step (call : BlockCall p m r n c) (lt : 64 * i + 64 ≤ n)
    (stage : BlockStage p m r n c i u heap) {post : State → Prop}
    (next : ∀ q g out, BlockStage p m r n c (i + 1) q out →
      Leads p lib ⟨0x777bf5#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨0x777bf5#64, u, g, heap, fs⟩ post := by
  obtain ⟨link, -, stack, top, args, guard, room, count, cap, fits, small, state, chunk, one, two,
    gap⟩ := call
  obtain ⟨data, u4, u0, u2, u3, u1, u7, kept, df, base, spill, words, changes⟩ := stage
  replace u3 := u3 (by omega)
  have enter := enter_loaded data.code
  x_run enter
  rw [toInt_small (by omega), ite_eq_right (by omega)]
  x_run enter 233
  have enough : 64 ≤ n - 64 * i := by omega
  have low : ∀ k < 5, (put (put (put (put (put u 11 (readLE heap (r 0 + 16#64) 4)) 10
      (readLE heap (r 0 + 12#64) 4)) 9 (readLE heap (r 0 + 8#64) 4)) 8
      (readLE heap (r 0 + 4#64) 4)) 6 (readLE heap (r 0) 4) (word k)).truncate 32 =
        (chaining heap (r 0))[k]!.toBitVec := by
    intro k five
    rw [chaining_get _ _ five]
    interval_cases k <;> simp only [↓readPut, GoRipemd160.word, Tokenizer.word, Nat.reduceMul,
      Nat.reduceAdd, BitVec.add_zero]
  generalize same : put (put (put (put (put (put (put u 13 _) 12 _) 11 _) 10 _) 9 _) 8 _) 6 _ = v
  have v0 : v 0 = r 0 := by rw [← same]; exact u0
  have v1 : v 1 = BitVec.ofNat 64 (n - 64 * i) := by rw [← same]; exact u1
  have v2 : v 2 = BitVec.ofNat 64 (64 * i) := by rw [← same]; exact u2
  have v3 : v 3 = r 3 + BitVec.ofNat 64 (64 * i) := by rw [← same]; exact u3
  have v4 : v 4 = r 4 - 144#64 := by rw [← same]; exact u4
  have v7 : v 7 = BitVec.ofNat 64 (c - 64 * i) := by rw [← same]; exact u7
  have v12 : v 12 = 0#64 := by rw [← same]; rfl
  have v13 : v 13 = 0#64 := by rw [← same]; rfl
  have v14 : v 14 = r 14 := by rw [← same]; exact kept 14 (by decide)
  have v46 : v 46 = r 46 := by rw [← same]; exact kept 46 (by decide)
  have v47 : v 47 = r 47 := by rw [← same]; exact kept 47 (by decide)
  have v48 : v 48 = u 48 := by rw [← same]; rfl
  replace low : ∀ k < 5, (v (word k)).truncate 32 = (chaining heap (r 0))[k]!.toBitVec := by
    intro k five
    rw [← low k five, ← same]
    interval_cases k <;> rfl
  clear same
  have area : r 4 - 144#64 + 4#64 = r 4 - 140#64 := by bv_decide
  refine (leads_words (n := n - 64 * i) data.code ?_ ?_ ?_ v1 enough (by omega) v12 v13).bind
    fun ⟨pc, q, g, h₂, seg⟩ ⟨at_, tls, regs, keep, loaded⟩ => ?_
  · rw [v4, area]
    region
  · rw [v3]
    exact ⟨Nat.mod_one _, by dsimp only; region⟩
  · rw [v3, v4, area]
    region
  dsimp only at at_ tls regs keep loaded
  subst at_ tls
  simp only [Keeps, wordRegs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at regs
  obtain ⟨q0, q1, q2, q3, q4, -, q6, q7, q8, q9, q10, q11, q14, q46, q47, q48⟩ := regs
  rw [v4] at q4 keep loaded
  rw [area] at keep loaded
  rw [v0] at q0
  have state₂ : chaining h₂ (r 0) = chaining heap (r 0) := chaining_changes keep (by region)
  have spill₂ : readLE h₂ (r 4 + 8#64) 8 = r 0 := (keep.read (by region)).trans spill
  have base₂ : readLE h₂ (r 4 - 8#64) 8 = r 5 := (keep.read (by region)).trans base
  have ready : Ready p h₂ q (block (ShortHash.ripemd160.words (slice heap (v 3) 64)) 0) := by
    refine ⟨data.frozen (frozen_changes keep (List.forall_mem_singleton.mpr
      (by dsimp only; region))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, block_size _ _, ?_⟩
    · rw [q4]
      region
    · rw [q4]
      region
    · rw [q4]
      region
    · rw [q4]
      region
    · rw [q0]
      region
    · rw [q0, q4]
      region
    · rw [q4, q0, show r 4 - 144#64 + 152#64 = r 4 + 8#64 by bv_decide]
      exact spill₂
    · intro k five
      rw [q0, state₂, ← low k five]
      interval_cases k
      · exact congrArg _ q6
      · exact congrArg _ q8
      · exact congrArg _ q9
      · exact congrArg _ q10
      · exact congrArg _ q11
    · rw [q4, area]
      exact loaded
  have input : slice heap (v 3) 64 = slice m (r 3 + BitVec.ofNat 64 (64 * i)) 64 := by
    rw [v3]
    exact slice_changes changes (by region)
  refine (leads_pass ready).bind fun ⟨pc, w, g, h₃, seg⟩ ⟨at_, tls, keep₂, regs, state₃⟩ => ?_
  dsimp only at at_ tls keep₂ regs state₃
  subst at_ tls
  simp only [Keeps, keptRegs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at regs
  obtain ⟨w0, w1, w2, w3, w4, -, w7, w14, w46, w47, w48⟩ := regs
  replace w4 : w 4 = r 4 - 144#64 := w4.trans q4
  replace w0 : w 0 = r 0 := w0.trans q0
  replace w1 : w 1 = BitVec.ofNat 64 (n - 64 * i) := (w1.trans q1).trans v1
  replace w2 : w 2 = BitVec.ofNat 64 (64 * i) := (w2.trans q2).trans v2
  replace w3 : w 3 = r 3 + BitVec.ofNat 64 (64 * i) := (w3.trans q3).trans v3
  replace w7 : w 7 = BitVec.ofNat 64 (c - 64 * i) := (w7.trans q7).trans v7
  replace w14 : w 14 = r 14 := (w14.trans q14).trans v14
  replace w46 : w 46 = r 46 := (w46.trans q46).trans v46
  replace w47 : w 47 = r 47 := (w47.trans q47).trans v47
  replace w48 : Forward w := by
    rw [Forward, w48, q48, v48]
    exact df
  replace keep₂ : Changes [(r 4 - 76#64, 4), (r 4 - 72#64, 64), (r 0, 20)] h₂ h₃ := by
    rw [passWrites, q4, q0, show r 4 - 144#64 + 68#64 = r 4 - 76#64 by bv_decide,
      show r 4 - 144#64 + 72#64 = r 4 - 72#64 by bv_decide] at keep₂
    exact keep₂
  rw [q0] at state₃
  replace state₃ : chaining h₃ (r 0) = ShortHash.ripemd160.rounds (chaining m (r 0))
      (slice m (r 3) (64 * (i + 1))) := by
    rw [state₃, state₂, words, input, Nat.mul_succ, slice_add, rounds_append _ _ _ _ (by
      rw [slice_length]; omega), rounds_one]
  replace data := ready.data.frozen (frozen_changes keep₂ (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, by region, by region⟩))
  have base₃ : readLE h₃ (r 4 - 8#64) 8 = r 5 := (keep₂.read (by region)).trans base₂
  have spill₃ : readLE h₃ (r 4 + 8#64) 8 = r 0 := (keep₂.read (by region)).trans spill₂
  replace enter := enter_loaded data.code
  x_run enter 181
  rw [count_lower (x := 18446744073709551552#64) (w := 64) (by decide) (by omega),
    count_lower (x := 18446744073709551552#64) (w := 64) (by decide) (by omega)]
  refine next _ _ _ ⟨data, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, state₃, ?_⟩
  all_goals try x_fact
  · intro more
    rw [step_left (by omega) (by omega), Nat.mul_succ, BitVec.ofNat_add]
  · rw [Nat.sub_sub, Nat.mul_succ]
  · rw [Nat.sub_sub, Nat.mul_succ]

/-- The loop over the blocks. -/
private theorem loop (call : BlockCall p m r n c) : ∀ left i u g heap, i + left = n / 64 →
    BlockStage p m r n c i u heap →
    Leads p lib ⟨0x777bf5#64, u, g, heap, fs⟩ (Compressed m r f fs n) := by
  intro left
  induction left with
  | zero =>
    intro i u g heap done stage
    obtain rfl : i = n / 64 := done
    have enter := enter_loaded stage.data.code
    have u1 := stage.left
    have small := call.small
    have fits := call.fits
    x_run enter
    rw [toInt_small (by omega), ite_eq_left (by omega)]
    exact closing call stage
  | succ left ih =>
    intro i u g heap done stage
    exact step call (by omega) stage fun q g out => ih (i + 1) q g out (by omega)

/-- The block function compresses the full blocks of its input into the chaining words. -/
theorem leads_block (data : BlockData p m) (call : BlockCall p m r n c) :
    Leads p lib ⟨0x777b40#64, r, f, m, fs⟩ (Compressed m r f fs n) := by
  have start {u g heap} := loop (lib := lib) (f := f) (fs := fs) call (n / 64) 0 u g heap
    (Nat.zero_add _)
  obtain ⟨link, df, stack, top, args, guard, room, count, cap, fits, small, state, chunk, one, two,
    gap⟩ := call
  have enter := enter_loaded data.code
  x_run enter
  rw [ite_eq_right (room.large (k := 16) (by decide) (by decide))]
  x_run enter 181
  refine start ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try x_fact
  · exact fun _ => trivial
  · rw [Nat.sub_zero]
  · rw [Nat.sub_zero]
  · rw [slice_none]
    exact chaining_changes (qs := [(r 4 - 144#64, 144), (r 4 + 8#64, 32)]) (by region) (by region)

end BtcLean.Impl.ISA.X86.GoRipemd160
