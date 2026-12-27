import BtcLean.Impl.ISA.Core.ShaBlocks
import BtcLean.Impl.ISA.Core.ShaDigest
import BtcLean.Impl.ISA.RV64.Reflect.WideRun
import BtcLean.Impl.ISA.RV64.WideCounts
import BtcLean.Impl.ISA.X86.GoBlock.Advance
import BtcLean.Impl.ISA.X86.GoBlock.Part
import BtcLean.Impl.ISA.X86.GoSha256.BlockCall
import BtcLean.Impl.ISA.X86.GoSha256.BlockPass
import BtcLean.Impl.ISA.X86.Wide.Services
import BtcLean.Impl.ISA.X86.Wide.Tactic
import Mathlib.Tactic.IntervalCases

/-!
  # btcd's SHA-256 block function on x86-64

  Checked claims:

  * `leads_block`: the function returns with the chaining words after all
    blocks of the message
  * it only writes to the chaining words, to its frame and to the argument
    slots of the caller
-/

namespace BtcLean.Impl.ISA.X86.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (chaining chaining_get rounds rounds_append rounds_nil sizeRounds
  slice slice_add slice_changes slice_length)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen count_lower count_mask slice_none)
open BtcLean.Impl.ISA.Symbolic
open GoBlock (step_left sum_low)
open Wide

/-- The first instructions of the block function and the end of its loop. -/
def enterCode : CodeImage where
  base := 0x90f1c0
  bytes := #[
    0x4c, 0x8d, 0xa4, 0x24, 0x28, 0xff, 0xff, 0xff, 0x4d, 0x3b, 0x66, 0x10, 0x0f, 0x86, 0xef, 0x02,
    0x00, 0x00, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0x50, 0x01, 0x00, 0x00, 0x48, 0x89, 0x9c,
    0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8d, 0x54,
    0x24, 0x04, 0xbe, 0x04, 0x00, 0x00, 0x00, 0x44, 0x0f, 0x11, 0x3a, 0x44, 0x0f, 0x11, 0x7a, 0x10,
    0x44, 0x0f, 0x11, 0x7a, 0x20, 0x44, 0x0f, 0x11, 0x7a, 0x30, 0x48, 0x83, 0xc2, 0x40, 0xff, 0xce,
    0x75, 0xe5, 0x8b, 0x10, 0x8b, 0x70, 0x04, 0x44, 0x8b, 0x40, 0x08, 0x44, 0x8b, 0x48, 0x0c, 0x44,
    0x8b, 0x50, 0x10, 0x44, 0x8b, 0x58, 0x14, 0x44, 0x8b, 0x60, 0x18, 0x44, 0x8b, 0x68, 0x1c, 0xeb,
    0x70, 0x48, 0x83, 0xc7, 0xc0, 0x48, 0x89, 0xf8, 0x48, 0xf7, 0xd8, 0x48, 0xc1, 0xf8, 0x3f, 0x83,
    0xe0, 0x40, 0x44, 0x01, 0xfa, 0x44, 0x8b, 0xbc, 0x24, 0x24, 0x01, 0x00, 0x00, 0x44, 0x01, 0xfe,
    0x44, 0x8b, 0xbc, 0x24, 0x20, 0x01, 0x00, 0x00, 0x45, 0x01, 0xf8, 0x44, 0x8b, 0xbc, 0x24, 0x1c,
    0x01, 0x00, 0x00, 0x45, 0x01, 0xf9, 0x44, 0x8b, 0xbc, 0x24, 0x18, 0x01, 0x00, 0x00, 0x45, 0x01,
    0xfa, 0x44, 0x8b, 0xbc, 0x24, 0x14, 0x01, 0x00, 0x00, 0x45, 0x01, 0xfb, 0x44, 0x8b, 0xbc, 0x24,
    0x10, 0x01, 0x00, 0x00, 0x45, 0x01, 0xfc, 0x44, 0x8b, 0xbc, 0x24, 0x0c, 0x01, 0x00, 0x00, 0x45,
    0x01, 0xfd, 0x48, 0x01, 0xc3, 0x48, 0x83, 0xc1, 0xc0, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x01, 0x00,
    0x00, 0x48, 0x83, 0xf9, 0x40, 0x0f, 0x8c, 0xef, 0x01, 0x00, 0x00]

/-- The last instructions of the block function. -/
def leaveCode : CodeImage where
  base := 0x90f49a
  bytes := #[
    0x89, 0x10, 0x89, 0x70, 0x04, 0x44, 0x89, 0x40, 0x08, 0x44, 0x89, 0x48, 0x0c, 0x44, 0x89, 0x50,
    0x10, 0x44, 0x89, 0x58, 0x14, 0x44, 0x89, 0x60, 0x18, 0x44, 0x89, 0x68, 0x1c, 0x48, 0x81, 0xc4,
    0x50, 0x01, 0x00, 0x00, 0x5d, 0x90, 0xc3]

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {f g : Flags}
  {fs : Word} {n c i : Nat}

set_option maxRecDepth 65536

private theorem enter_loaded (code : blockCode.Loaded (user p) m) : Loaded p enterCode m :=
  code.piece enterCode 0 (by rfl) (by decide) (by decide +kernel)

private theorem leave_loaded (code : blockCode.Loaded (user p) m) : Loaded p leaveCode m :=
  code.piece leaveCode 0x2da (by rfl) (by decide) (by decide +kernel)

private theorem chaining_size (m : Memory) (d : Word) : (chaining m d).size = 8 := by
  simp [chaining]

/-- The chaining words after the blocks. -/
abbrev Compressed (m : Memory) (r : Nat → Word) (f : Flags) (fs : Word) (n : Nat) :
    State → Prop :=
  Returned savedGo ⟨0x90f1c0#64, r, f, m, fs⟩ [(r 4 - 344#64, 344), (r 4 + 8#64, 32), (r 0, 32)]
    fun _ out => chaining out (r 0) =
      rounds (chaining m (r 0)) (slice m (r 3) (64 * n))

/-- After the last block, the function stores the chaining words and returns. -/
private theorem closing (call : BlockCall p m r n c) (stage : BlockStage p m r n c n u heap) :
    Leads p lib ⟨0x90f49a#64, u, g, heap, fs⟩ (Compressed m r f fs n) := by
  obtain ⟨link, -, stack, top, args, guard, room, count, cap, fits, small, state, chunk, one, two,
    gap⟩ := call
  obtain ⟨data, u4, u0, -, -, -, kept, df, base, spill, words, changes⟩ := stage
  have code := leave_loaded data.code
  have slot : readLE heap (r 4) 8 = readLE m (r 4) 8 := by
    x_fact
  x_run code
  x_return
  have size := sizeRounds (chaining_size m (r 0)) (slice m (r 3) (64 * n))
  refine Array.ext (by rw [size, chaining_size]) fun k lt lt' => ?_
  have eight : k < 8 := lt'.trans_eq size
  have value := words k eight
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
      Leads p lib ⟨0x90f2a1#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨0x90f2a1#64, u, g, heap, fs⟩ post := by
  obtain ⟨link, -, stack, top, args, guard, room, count, cap, fits, small, state, chunk, one, two,
    gap⟩ := call
  obtain ⟨data, u4, u0, u3, u1, u7, kept, df, base, spill, words, changes⟩ := stage
  replace u3 := u3 lt
  have enter := enter_loaded data.code
  x_run enter
  rw [toInt_small (by omega), ite_eq_right (by omega)]
  have size := sizeRounds (chaining_size m (r 0)) (slice m (r 3) (64 * i))
  refine (leads_pass (r := u) data ?_ ?_ ?_ ?_ size words).bind
    fun ⟨pc, q, g, out, seg⟩ ⟨at_, tls, keep, regs, first, olds, sums⟩ => ?_
  · rw [u4]
    region
  · rw [u3]
    exact ⟨Nat.mod_one _, by dsimp only; region⟩
  · rw [u4, u3]
    region
  · rw [u4]
    exact apart_fixed data.tableFixed stack.write (by region) fun _ hit => hit
  dsimp only at at_ tls keep regs first olds sums
  subst at_ tls
  simp only [Keeps, GoBlock.keptRegs, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at regs
  obtain ⟨q1, q3, q4, q5, q7, q14, q46, q47, q48⟩ := regs
  replace q4 : q 4 = r 4 - 344#64 := q4.trans u4
  replace q3 : q 3 = r 3 + BitVec.ofNat 64 (64 * i) := q3.trans u3
  replace q1 : q 1 = BitVec.ofNat 64 (64 * (n - i)) := q1.trans u1
  replace q7 : q 7 = BitVec.ofNat 64 (c - 64 * i) := q7.trans u7
  rw [u4] at keep
  replace sums : ∀ k < 8, (rounds (chaining m (r 0))
      (slice m (r 3) (64 * (i + 1))))[k]!.toBitVec =
        BitVec.truncate 32 (u (word k)) + BitVec.truncate 32 (q (word k)) := by
    intro k eight
    rw [words k eight, ← sums k eight, Nat.mul_succ, slice_add, rounds_append _ _ _ (by
      rw [slice_length]; omega)]
    congr 3
    rw [u3]
    exact (slice_changes (qs := [(r 4 - 344#64, 344), (r 4 + 8#64, 32)]) (by region)
      (by region)).symm
  replace first : (q 15).truncate 32 = (u 2).truncate 32 := first.trans (words 0 (by decide)).symm
  replace olds : ∀ k, 1 ≤ k → k < 8 → (readLE out (r 4 +
      (BitVec.ofNat 64 (oldSlot k) - 344#64)) 4).truncate 32 = (u (word k)).truncate 32 := by
    intro k one lt
    rw [words k lt, ← olds k one lt, u4]
    congr 2
    generalize BitVec.ofNat 64 (oldSlot k) = x
    bv_omega
  have same : Frozen (user p) heap out := frozen_changes keep
    (List.forall_mem_singleton.mpr (by dsimp only; region))
  replace data := data.frozen same
  replace enter := enter_loaded data.code
  x_run enter 225
  rw [count_lower (x := 18446744073709551552#64) (w := 64) (by decide) (by omega),
    count_lower (x := 18446744073709551552#64) (w := 64) (by decide) (by omega)]
  refine next _ _ _ ⟨data, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try x_fact
  · intro more
    rw [step_left (by omega) (by omega), Nat.mul_succ, BitVec.ofNat_add]
  · congr 1
    omega
  · rw [Nat.sub_sub, Nat.mul_succ]
  · intro k eight
    rw [sums k eight]
    interval_cases k <;> simp only [↓readPut, word]
    · exact sum_low first
    · exact sum_low (olds 1 (by decide) (by decide))
    · exact sum_low (olds 2 (by decide) (by decide))
    · exact sum_low (olds 3 (by decide) (by decide))
    · exact sum_low (olds 4 (by decide) (by decide))
    · exact sum_low (olds 5 (by decide) (by decide))
    · exact sum_low (olds 6 (by decide) (by decide))
    · exact sum_low (olds 7 (by decide) (by decide))

/-- The loop over the blocks. -/
private theorem loop (call : BlockCall p m r n c) : ∀ left i u g heap, i + left = n →
    BlockStage p m r n c i u heap →
    Leads p lib ⟨0x90f2a1#64, u, g, heap, fs⟩ (Compressed m r f fs n) := by
  intro left
  induction left with
  | zero =>
    intro i u g heap done stage
    obtain rfl : i = n := done
    have enter := enter_loaded stage.data.code
    have u1 := stage.left
    rw [Nat.sub_self] at u1
    x_run enter
    exact closing call stage
  | succ left ih =>
    intro i u g heap done stage
    exact step call (by omega) stage fun q g out => ih (i + 1) q g out (by omega)

/-- The block function compresses the blocks of the message into the chaining words. -/
theorem leads_block (data : BlockData p m) (call : BlockCall p m r n c) :
    Leads p lib ⟨0x90f1c0#64, r, f, m, fs⟩ (Compressed m r f fs n) := by
  have start {u g heap} := loop (lib := lib) (f := f) (fs := fs) call n 0 u g heap (Nat.zero_add n)
  obtain ⟨link, df, stack, top, args, guard, room, count, cap, fits, small, state, chunk, one, two,
    gap⟩ := call
  have enter := enter_loaded data.code
  x_run enter 55
  rw [ite_eq_right (room.large (k := 216) (by decide) (by decide))]
  iterate 5 x_run enter 55
  x_run enter 225
  refine start ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try x_fact
  · exact fun _ => trivial
  · rw [Nat.sub_zero]
  · rw [Nat.sub_zero]
  · intro k eight
    rw [slice_none, rounds_nil, chaining_get _ _ eight]
    interval_cases k <;> simp only [↓readPut, word, Tokenizer.word, Nat.reduceMul, BitVec.add_zero]

end BtcLean.Impl.ISA.X86.GoSha256
