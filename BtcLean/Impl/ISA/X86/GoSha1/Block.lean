import BtcLean.Impl.ISA.RV64.Reflect.WideRun
import BtcLean.Impl.ISA.RV64.WideCounts
import BtcLean.Impl.ISA.X86.GoBlock.Advance
import BtcLean.Impl.ISA.X86.GoBlock.Part
import BtcLean.Impl.ISA.X86.GoSha1.BlockCall
import BtcLean.Impl.ISA.X86.GoSha1.BlockPass
import BtcLean.Impl.ISA.X86.Wide.Services
import BtcLean.Impl.ISA.X86.Wide.Tactic
import Mathlib.Tactic.IntervalCases

/-!
  # btcd's SHA-1 block function on x86-64

  Checked claims:

  * `leads_block`: the function returns with the chaining words after all
    blocks of the message
  * it only writes to the chaining words, to its frame and to the argument
    slots of the caller
-/

namespace BtcLean.Impl.ISA.X86.GoSha1

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.Sha (slice slice_add slice_changes slice_length)
open BtcLean.Impl.ISA.Core.ShortHash (chaining chaining_changes chaining_get rounds_append
  rounds_size)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen count_lower count_mask slice_none)
open BtcLean.Impl.ISA.Symbolic
open GoBlock (step_left sum_low)
open Wide

/-- The first instructions of the block function and the end of its loop. -/
def enterCode : CodeImage where
  base := 0x599260
  bytes := #[
    0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x70, 0x48, 0x89, 0x9c, 0x24, 0x88, 0x00, 0x00, 0x00,
    0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8d, 0x14, 0x24, 0x44, 0x0f, 0x11, 0x3a,
    0x44, 0x0f, 0x11, 0x7a, 0x10, 0x44, 0x0f, 0x11, 0x7a, 0x20, 0x44, 0x0f, 0x11, 0x7a, 0x30, 0x8b,
    0x10, 0x8b, 0x70, 0x04, 0x44, 0x8b, 0x40, 0x08, 0x44, 0x8b, 0x48, 0x0c, 0x44, 0x8b, 0x50, 0x10,
    0xeb, 0x3e, 0x48, 0x83, 0xc7, 0xc0, 0x48, 0x89, 0xf8, 0x48, 0xf7, 0xd8, 0x48, 0xc1, 0xf8, 0x3f,
    0x83, 0xe0, 0x40, 0x44, 0x01, 0xea, 0x44, 0x01, 0xfe, 0x45, 0x01, 0xe0, 0x45, 0x01, 0xd9, 0x44,
    0x8b, 0x5c, 0x24, 0x40, 0x45, 0x01, 0xda, 0x48, 0x01, 0xc3, 0x48, 0x83, 0xc1, 0xc0, 0x48, 0x8b,
    0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x90,
    0x48, 0x83, 0xf9, 0x40, 0x0f, 0x8c, 0x64, 0x02, 0x00, 0x00]

/-- The last instructions of the block function. -/
def leaveCode : CodeImage where
  base := 0x59954e
  bytes := #[
    0x89, 0x10, 0x89, 0x70, 0x04, 0x44, 0x89, 0x40, 0x08, 0x44, 0x89, 0x48, 0x0c, 0x44, 0x89, 0x50,
    0x10, 0x48, 0x83, 0xc4, 0x70, 0x5d, 0xc3]

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {f g : Flags}
  {fs : Word} {n c i : Nat}

set_option maxRecDepth 65536

private theorem enter_loaded (code : blockCode.Loaded (user p) m) : Loaded p enterCode m :=
  code.piece enterCode 0 (by rfl) (by decide) (by decide +kernel)

private theorem leave_loaded (code : blockCode.Loaded (user p) m) : Loaded p leaveCode m :=
  code.piece leaveCode 0x2ee (by rfl) (by decide) (by decide +kernel)

private theorem chaining_size (m : Memory) (d : Word) : (chaining m d).size = 5 := by
  simp [chaining]

/-- The chaining words after the blocks. -/
abbrev Compressed (m : Memory) (r : Nat → Word) (f : Flags) (fs : Word) (n : Nat) : State → Prop :=
  Returned savedGo ⟨0x599260#64, r, f, m, fs⟩ [(r 4 - 120#64, 120), (r 4 + 8#64, 32), (r 0, 20)]
    fun _ out => chaining out (r 0) =
      ShortHash.sha1.rounds (chaining m (r 0)) (slice m (r 3) (64 * n))

/-- After the last block, the function stores the chaining words and returns. -/
private theorem closing (call : BlockCall p m r n c) (stage : BlockStage p m r n c n u heap) :
    Leads p lib ⟨0x59954e#64, u, g, heap, fs⟩ (Compressed m r f fs n) := by
  obtain ⟨link, -, stack, top, args, count, cap, fits, small, state, chunk, one, two, gap⟩ := call
  obtain ⟨code, u4, u0, -, -, -, kept, df, base, spill, words, changes⟩ := stage
  have code := leave_loaded code
  have slot : readLE heap (r 4) 8 = readLE m (r 4) 8 := by
    x_fact
  x_run code
  x_return
  have size := rounds_size .sha1 (chaining_size m (r 0)) (slice m (r 3) (64 * n))
  refine Array.ext (by rw [size, chaining_size]) fun k lt lt' => ?_
  have five : k < 5 := lt'.trans_eq size
  have value := words k five
  rw [getElem!_pos _ k lt'] at value
  simp only [chaining, Array.getElem_ofFn]
  refine UInt32.toBitVec_inj.mp (Eq.trans ?_ value)
  interval_cases k <;>
  · change BitVec.truncate 32 (readLE _ _ 4) = BitVec.truncate 32 (u _)
    simp only [word, Tokenizer.word, Nat.reduceMul]
    x_simp

/-- One block. -/
private theorem step (call : BlockCall p m r n c) (lt : i < n)
    (stage : BlockStage p m r n c i u heap) {post : State → Prop}
    (next : ∀ q g out, BlockStage p m r n c (i + 1) q out →
      Leads p lib ⟨0x5992e0#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨0x5992e0#64, u, g, heap, fs⟩ post := by
  obtain ⟨link, -, stack, top, args, count, cap, fits, small, state, chunk, one, two, gap⟩ := call
  obtain ⟨code, u4, u0, u3, u1, u7, kept, df, base, spill, words, changes⟩ := stage
  replace u3 := u3 lt
  have enter := enter_loaded code
  x_run enter
  rw [toInt_small (by omega), ite_eq_right (by omega)]
  have size := rounds_size .sha1 (chaining_size m (r 0)) (slice m (r 3) (64 * i))
  refine (leads_pass (r := u) code ?_ ?_ ?_ size words).bind
    fun ⟨pc, q, g, out, seg⟩ ⟨at_, tls, keep, regs, olds, last, sums⟩ => ?_
  · rw [u4]
    region
  · rw [u3]
    exact ⟨Nat.mod_one _, by dsimp only; region⟩
  · rw [u4, u3]
    region
  dsimp only at at_ tls keep regs olds last sums
  subst at_ tls
  simp only [Keeps, GoBlock.keptRegs, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at regs
  obtain ⟨q1, q3, q4, q5, q7, q14, q46, q47, q48⟩ := regs
  replace q4 : q 4 = r 4 - 120#64 := q4.trans u4
  replace q3 : q 3 = r 3 + BitVec.ofNat 64 (64 * i) := q3.trans u3
  replace q1 : q 1 = BitVec.ofNat 64 (64 * (n - i)) := q1.trans u1
  replace q7 : q 7 = BitVec.ofNat 64 (c - 64 * i) := q7.trans u7
  rw [u4] at keep last
  replace sums : ∀ k < 5, (ShortHash.sha1.rounds (chaining m (r 0))
      (slice m (r 3) (64 * (i + 1))))[k]!.toBitVec =
        BitVec.truncate 32 (u (word k)) + BitVec.truncate 32 (q (word k)) := by
    intro k five
    rw [words k five, ← sums k five, Nat.mul_succ, slice_add, rounds_append _ _ _ _ (by
      rw [slice_length]; omega)]
    congr 3
    rw [u3]
    exact (slice_changes (qs := [(r 4 - 120#64, 120), (r 4 + 8#64, 32)]) (by region)
      (by region)).symm
  replace olds : ∀ k < 4, (q (Reflect.nth 0 k [13, 15, 12, 11])).truncate 32 =
      (u (word k)).truncate 32 :=
    fun k four => (olds k four).trans (words k (by omega)).symm
  replace last : (readLE out (r 4 + 18446744073709551560#64) 4).truncate 32 =
      (u 10).truncate 32 := by
    rw [show u 10 = u (word 4) from rfl, words 4 (by decide), ← last,
      show r 4 - 120#64 + 64#64 = r 4 + 18446744073709551560#64 by bv_decide]
  have same : Frozen (user p) heap out := frozen_changes keep
    (List.forall_mem_singleton.mpr (by dsimp only; region))
  replace code := code.frozen same
  replace enter := enter_loaded code
  x_run enter 128
  rw [count_lower (x := 18446744073709551552#64) (w := 64) (by decide) (by omega),
    count_lower (x := 18446744073709551552#64) (w := 64) (by decide) (by omega)]
  refine next _ _ _ ⟨code, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try x_fact
  · intro more
    rw [step_left (by omega) (by omega), Nat.mul_succ, BitVec.ofNat_add]
  · congr 1
    omega
  · rw [Nat.sub_sub, Nat.mul_succ]
  · intro k five
    rw [sums k five]
    interval_cases k <;> simp only [↓readPut, word]
    · exact sum_low (olds 0 (by decide))
    · exact sum_low (olds 1 (by decide))
    · exact sum_low (olds 2 (by decide))
    · exact sum_low (olds 3 (by decide))
    · exact sum_low last

/-- The loop over the blocks. -/
private theorem loop (call : BlockCall p m r n c) : ∀ left i u g heap, i + left = n →
    BlockStage p m r n c i u heap →
    Leads p lib ⟨0x5992e0#64, u, g, heap, fs⟩ (Compressed m r f fs n) := by
  intro left
  induction left with
  | zero =>
    intro i u g heap done stage
    obtain rfl : i = n := done
    have enter := enter_loaded stage.code
    have u1 := stage.left
    rw [Nat.sub_self] at u1
    x_run enter
    exact closing call stage
  | succ left ih =>
    intro i u g heap done stage
    exact step call (by omega) stage fun q g out => ih (i + 1) q g out (by omega)

/-- The block function compresses the blocks of the message into the chaining words. -/
theorem leads_block (code : blockCode.Loaded (user p) m) (call : BlockCall p m r n c) :
    Leads p lib ⟨0x599260#64, r, f, m, fs⟩ (Compressed m r f fs n) := by
  have start {u g heap} := loop (lib := lib) (f := f) (fs := fs) call n 0 u g heap (Nat.zero_add n)
  obtain ⟨link, df, stack, top, args, count, cap, fits, small, state, chunk, one, two, gap⟩ := call
  have enter := enter_loaded code
  x_run enter 128
  refine start ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try x_fact
  · exact fun _ => trivial
  · rw [Nat.sub_zero]
  · rw [Nat.sub_zero]
  · intro k five
    have none (s : Array UInt32) : ShortHash.sha1.rounds s [] = s := rfl
    rw [slice_none, none, chaining_get _ _ five]
    interval_cases k <;> simp only [↓readPut, word, Tokenizer.word, Nat.reduceMul, BitVec.add_zero]

end BtcLean.Impl.ISA.X86.GoSha1
