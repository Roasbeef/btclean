import BtcLean.Impl.ISA.Core.ShortHashWords
import BtcLean.Impl.ISA.RV64.Reflect.WideRun
import BtcLean.Impl.ISA.RV64.WideCounts
import BtcLean.Impl.ISA.X86.GoRipemd160.BlockParts
import BtcLean.Impl.ISA.X86.Wide.Services
import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # The words of a block in btcd's RIPEMD-160 on x86-64

  The function copies the words one at a time. Before each load it compares
  the index of each byte with the length of the slice.

  Checked claims:
  * `leads_words`: after the loop the sixteen words are in the frame.
-/

namespace BtcLean.Impl.ISA.X86.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.Core.ShortHash (block block_word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {u q : Nat → Word} {n k : Nat}
  {f g : Flags} {fs : Word}

/-- The registers that the loop keeps. -/
def wordRegs : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 46, 47, 48]

/-- The words of the block at `a`. -/
abbrev blockWord (m : Memory) (a : Word) (k : Nat) : BitVec 32 :=
  (block (ShortHash.ripemd160.words (slice m a 64)) 0)[k]!.toBitVec

/-- The state after `k` words. -/
structure WordStage (p : Permissions) (m : Memory) (u : Nat → Word) (k : Nat)
    (q : Nat → Word) (heap : Memory) : Prop where
  /-- The function is in memory. -/
  code : blockCode.Loaded (user p) heap
  /-- The number of bytes. -/
  bytes : q 13 = BitVec.ofNat 64 (4 * k)
  /-- The number of words. -/
  count : q 12 = BitVec.ofNat 64 k
  /-- These registers do not change. -/
  regs : Keeps wordRegs q u
  /-- The memory that differs. -/
  changes : Changes [(u 4 + 4#64, 64)] m heap
  /-- The words in the frame. -/
  words : ∀ j < k, (readLE heap (u 4 + 4#64 + BitVec.ofNat 64 (4 * j)) 4).truncate 32 =
    blockWord m (u 3) j

set_option maxRecDepth 65536

/-- One word. -/
theorem word_round (frame : Owned (reads p) (writes p) 1 (u 4 + 4#64, 64))
    (chunk : Shown (reads p) 1 (u 3, 64)) (gap : Apart (u 4 + 4#64, 64) (u 3, 64))
    (size : u 1 = BitVec.ofNat 64 n) (enough : 64 ≤ n)
    (small : n < 2 ^ 63) (lt : k < 16) (stage : WordStage p m u k q heap) :
    Leads p lib ⟨0x774c29#64, q, g, heap, fs⟩ fun t =>
      t.pc = 0x774c29#64 ∧ t.fsBase = fs ∧ WordStage p m u (k + 1) t.regs t.mem := by
  obtain ⟨code, q13, q12, regs, changes, words⟩ := stage
  simp only [Keeps, wordRegs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at regs
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q14, q46, q47, q48⟩ := regs
  rw [size] at q1
  have shift : BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4 * k) := by
    bv_omega
  have load : RV64.Span (reads p) (u 3 + BitVec.ofNat 64 (4 * k)) 4 :=
    chunk.read.field (4 * k) 4 (by omega)
  have store : RV64.Span (writes p) (u 4 + (BitVec.ofNat 64 k <<< 2 + 4#64)) 4 := by
    rw [shift, BitVec.add_comm (BitVec.ofNat 64 (4 * k)), ← BitVec.add_assoc]
    exact frame.write.field (4 * k) 4 (by omega)
  have enter := enter_loaded code
  x_run enter
  rw [toInt_small (by omega), ite_eq_right (by omega)]
  x_run enter
  rw [toNat_small (by omega), toNat_small (by omega), ite_eq_right (by omega)]
  iterate 2
    x_run enter
    rw [← BitVec.ofNat_add, toNat_small (by omega), toNat_small (by omega), ite_eq_right (by omega)]
  x_run enter
  rw [← BitVec.ofNat_add, toNat_small (by omega), toNat_small (by omega), ite_eq_left (by omega)]
  x_run enter 233
  rw [shift, BitVec.add_comm (BitVec.ofNat 64 (4 * k)), ← BitVec.add_assoc] at code ⊢
  have same (x : Word) : Changes [(u 4 + 4#64 + BitVec.ofNat 64 (4 * k), 4)] heap
      (storeLE 4 heap (u 4 + 4#64 + BitVec.ofNat 64 (4 * k)) x) :=
    changes_store .refl (fun _ h => h) (.head _) x
  refine .done ⟨rfl, rfl, code, ?_, ?_, ?_, ?_, ?_⟩
  · exact (BitVec.add_comm _ _).trans (BitVec.ofNat_add (4 * k) 4).symm
  · exact (BitVec.ofNat_add k 1).symm
  · simp only [Keeps, wordRegs, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨q0, q1.trans size.symm, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q14, q46, q47, q48⟩
  · dsimp only
    region
  · intro j lt'
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt' with old | rfl
    · rw [← words j old]
      congr 1
      refine (same _).read (List.forall_mem_singleton.mpr ?_)
      exact (apart_of .add .add (by clear * - old lt; bv_omega)
        (by clear * - old lt; bv_omega)).reads
    · rw [read_four, blockWord, block_word _ _ _ lt]
      exact (BitVec.setWidth_setWidth_of_le _ (by decide)).trans (BitVec.setWidth_eq _)

/-- The loop over the words. -/
theorem leads_words (code : blockCode.Loaded (user p) m)
    (frame : Owned (reads p) (writes p) 1 (u 4 + 4#64, 64))
    (chunk : Shown (reads p) 1 (u 3, 64)) (gap : Apart (u 4 + 4#64, 64) (u 3, 64))
    (size : u 1 = BitVec.ofNat 64 n) (enough : 64 ≤ n) (small : n < 2 ^ 63)
    (count : u 12 = 0#64) (bytes : u 13 = 0#64) :
    Leads p lib ⟨0x774c29#64, u, f, m, fs⟩ fun t => t.pc = 0x774c65#64 ∧ t.fsBase = fs ∧
      Keeps wordRegs t.regs u ∧ Changes [(u 4 + 4#64, 64)] m t.mem ∧
      ∀ j < 16, (readLE t.mem (u 4 + 4#64 + BitVec.ofNat 64 (4 * j)) 4).truncate 32 =
        blockWord m (u 3) j := by
  have rounds : ∀ k ≤ 16, Leads p lib ⟨0x774c29#64, u, f, m, fs⟩ fun t =>
      t.pc = 0x774c29#64 ∧ t.fsBase = fs ∧ WordStage p m u k t.regs t.mem := by
    intro k
    induction k with
    | zero =>
      exact fun _ => .done ⟨rfl, rfl, code, bytes, count, fun _ _ => rfl, .refl,
        fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro le
      refine (ih (by omega)).bind fun ⟨_, q, g, heap, seg⟩ ⟨at_, tls, stage⟩ => ?_
      cases at_
      cases tls
      exact word_round frame chunk gap size enough small le stage
  refine (rounds 16 le_rfl).bind fun ⟨_, q, g, heap, seg⟩ ⟨at_, tls, stage⟩ => ?_
  dsimp only at at_ tls
  subst at_ tls
  obtain ⟨code, q13, q12, regs, changes, words⟩ := stage
  dsimp only at q12 regs
  have enter := enter_loaded code
  x_run enter
  exact .done ⟨rfl, rfl, regs, changes, words⟩

end BtcLean.Impl.ISA.X86.GoRipemd160
