import BtcLean.Impl.ISA.Core.ShortHashWords
import BtcLean.Impl.ISA.RV64.GoRipemd160.BlockParts
import BtcLean.Impl.ISA.RV64.Reflect.WideRun
import BtcLean.Impl.ISA.RV64.WideCounts
import BtcLean.Impl.ISA.RV64.WideGo
import BtcLean.Impl.ISA.RV64.WideServices

/-!
  # The words of a block in btcd's RIPEMD-160 on RV64

  The function builds each word from four bytes. Before each load it compares
  the index with the length of the slice.

  Checked claims:
  * `leads_words`: after the loop the sixteen words are in the frame.
-/

namespace BtcLean.Impl.ISA.RV64.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word State Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.Reflect
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.Sha (slice slice_changes)
open BtcLean.Impl.ISA.Core.ShortHash (block block_word)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {u q : Nat → Word} {n k : Nat}

/-- The registers that the loop keeps. -/
def wordRegs : List Nat := [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 27]

/-- The words of the block at `a`. -/
abbrev blockWord (m : Memory) (a : Word) (k : Nat) : BitVec 32 :=
  (block (ShortHash.ripemd160.words (slice m a 64)) 0)[k]!.toBitVec

/-- The state after `k` words. -/
structure WordStage (p : Permissions) (m : Memory) (u : Nat → Word) (k : Nat)
    (q : Nat → Word) (heap : Memory) : Prop where
  /-- The function is in memory. -/
  code : blockCode.Loaded p heap
  /-- The number of bytes. -/
  bytes : q 16 = BitVec.ofNat 64 (4 * k)
  /-- The number of words. -/
  count : q 17 = BitVec.ofNat 64 k
  /-- These registers do not change. -/
  regs : ∀ j ∈ wordRegs, q j = u j
  /-- The memory that differs. -/
  changes : Changes [(u 2 + 8#64, 64)] m heap
  /-- The words in the frame. -/
  words : ∀ j < k, (readLE heap (u 2 + 8#64 + BitVec.ofNat 64 (4 * j)) 4).truncate 32 =
    blockWord m (u 11) j

set_option maxRecDepth 65536

/-- A part of an aligned range at a multiple of its size. -/
private theorem part_access {permit : Word → Prop} {a : Word} {al w j : Nat}
    (align : a.toNat % al = 0) (span : Span permit a 64) (fits : w * j + w ≤ 64)
    (dvd : al % w = 0) (pow : 2 ^ 64 % w = 0) :
    DataAccess permit (a + BitVec.ofNat 64 (w * j)) w := by
  have off : (BitVec.ofNat 64 (w * j) - 0).toNat = w * j := by
    rw [show BitVec.ofNat 64 (w * j) - 0 = _ from BitVec.sub_zero _]
    exact toNat_small (by omega)
  exact access_of .add .base (by rw [off]; omega) dvd pow
    (by rw [off, Nat.mul_mod_right]) align span

/-- A word that is made of its four bytes. -/
private theorem word_bytes (m : Memory) (a : Word) :
    (readLE m (a + 3#64) 1 <<< 24 ||| (readLE m (a + 2#64) 1 <<< 16 |||
      (readLE m (a + 1#64) 1 <<< 8 ||| readLE m a 1))).truncate 32 =
        (readLE m a 4).truncate 32 := by
  simp only [readLE, BitVec.add_zero, BitVec.ofNat_eq_ofNat]
  bv_decide

/-- One word. -/
theorem word_round (frame : Owned p.readable p.writable 8 (u 2 + 8#64, 64))
    (chunk : Shown p.readable 1 (u 11, 64)) (gap : Apart (u 2 + 8#64, 64) (u 11, 64))
    (slots : u 5 = u 2 + 8#64) (size : u 12 = BitVec.ofNat 64 n) (enough : 64 ≤ n)
    (small : n < 2 ^ 63) (lt : k < 16) (stage : WordStage p m u k q heap) :
    Leads p lib ⟨2833974#64, q, heap⟩ fun t =>
      t.pc = 2833974#64 ∧ WordStage p m u (k + 1) t.regs t.mem := by
  obtain ⟨code, q16, q17, regs, changes, words⟩ := stage
  simp only [wordRegs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at regs
  obtain ⟨q1, q2, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q27⟩ := regs
  rw [slots] at q5
  rw [size] at q12
  have enter := enter_loaded code
  have read (j : Nat) (le : j < 4) :
      DataAccess p.readable (BitVec.ofNat 64 (4 * k) + (BitVec.ofNat 64 j + u 11)) 1 := by
    have := part_access (w := 1) (j := 4 * k + j) chunk.aligned chunk.read (by omega) (by decide)
      (by decide)
    rwa [Nat.one_mul, BitVec.add_comm, BitVec.ofNat_add, BitVec.add_assoc] at this
  have shift : BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4 * k) := by
    bv_omega
  have store : DataAccess p.writable (BitVec.ofNat 64 k <<< 2 + (u 2 + 8#64)) 4 := by
    rw [shift, BitVec.add_comm]
    exact part_access (w := 4) frame.aligned frame.write (by omega) (by decide) (by decide)
  have next {j : Nat} (le : j < 4) :
      (BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j).toNat < (BitVec.ofNat 64 n).toNat := by
    rw [← BitVec.ofNat_add, toNat_small (by omega), toNat_small (by omega)]
    omega
  have one := next (j := 0) (by decide)
  rw [BitVec.add_zero] at one
  rv_run enter
  rw [toInt_small (by omega)]
  refine leads_branch (fun h => absurd h (by omega)) fun _ => ?_
  rv_run enter
  refine leads_branch (fun h => absurd one (Nat.not_lt_of_le h)) fun _ => ?_
  rv_run enter
  refine leads_branch (fun h => absurd (next (j := 1) (by decide)) (Nat.not_lt_of_le h)) fun _ => ?_
  rv_run enter
  swap
  · exact read 1 (by decide)
  refine leads_branch (fun h => absurd (next (j := 2) (by decide)) (Nat.not_lt_of_le h)) fun _ => ?_
  rv_run enter
  swap
  · exact read 2 (by decide)
  refine leads_branch (fun _ => ?_) fun h => absurd (next (j := 3) (by decide)) h
  rv_run enter 262
  rotate_left
  · exact store
  · exact read 3 (by decide)
  have load (j : Nat) (le : j < 4) :
      readLE heap (BitVec.ofNat 64 (4 * k) + (BitVec.ofNat 64 j + u 11)) 1 =
        readLE m (u 11 + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j) 1 := by
    rw [← BitVec.add_assoc, BitVec.add_comm _ (u 11), ← BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    exact changes.read ((Clear.single gap.reads).field (4 * k + j) 1 (by omega))
  have loads := And.intro (load 1 (by decide)) (And.intro (load 2 (by decide)) (load 3 (by decide)))
  simp only [loads.1, loads.2.1, loads.2.2] at code ⊢
  rw [shift, BitVec.add_comm _ (u 2 + 8#64)] at code ⊢
  have same (x : Word) : Changes [(u 2 + 8#64 + BitVec.ofNat 64 (4 * k), 4)] heap
      (storeLE 4 heap (u 2 + 8#64 + BitVec.ofNat 64 (4 * k)) x) :=
    changes_store .refl (fun _ h => h) (.head _) x
  refine .done ⟨rfl, code, ?_, ?_, ?_, ?_, ?_⟩
  · exact (BitVec.ofNat_add (4 * k) 4).symm
  · exact (BitVec.ofNat_add k 1).symm
  · simp only [wordRegs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨q1, q2, q5.trans slots.symm, q6, q7, q8, q9, q10, q11, q12.trans size.symm, q13, q14,
      q15, q27⟩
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
      refine Eq.trans ?_ (word_bytes m (u 11 + BitVec.ofNat 64 (4 * j)))
      generalize readLE m _ 1 <<< 24 ||| _ = x
      bv_decide

/-- The loop over the words. -/
theorem leads_words (code : blockCode.Loaded p m)
    (frame : Owned p.readable p.writable 8 (u 2 + 8#64, 64))
    (chunk : Shown p.readable 1 (u 11, 64)) (gap : Apart (u 2 + 8#64, 64) (u 11, 64))
    (slots : u 5 = u 2 + 8#64) (size : u 12 = BitVec.ofNat 64 n) (enough : 64 ≤ n)
    (small : n < 2 ^ 63) (bytes : u 16 = 0#64) (count : u 17 = 0#64) :
    Leads p lib ⟨2833974#64, u, m⟩ fun t => t.pc = 2834044#64 ∧ t.regs 18 = 16#64 ∧
      (∀ j ∈ wordRegs, t.regs j = u j) ∧ Changes [(u 2 + 8#64, 64)] m t.mem ∧
      ∀ j < 16, (readLE t.mem (u 2 + 8#64 + BitVec.ofNat 64 (4 * j)) 4).truncate 32 =
        blockWord m (u 11) j := by
  have rounds : ∀ k ≤ 16, Leads p lib ⟨2833974#64, u, m⟩ fun t =>
      t.pc = 2833974#64 ∧ WordStage p m u k t.regs t.mem := by
    intro k
    induction k with
    | zero =>
      exact fun _ => .done ⟨rfl, code, bytes, count, fun _ _ => rfl, .refl,
        fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro le
      refine (ih (by omega)).bind fun ⟨_, q, heap⟩ ⟨at_, stage⟩ => ?_
      cases at_
      exact word_round frame chunk gap slots size enough small le stage
  refine (rounds 16 le_rfl).bind fun ⟨_, q, heap⟩ ⟨at_, stage⟩ => ?_
  dsimp only at at_
  subst at_
  obtain ⟨code, q16, q17, regs, changes, words⟩ := stage
  dsimp only at q17 regs
  have enter := enter_loaded code
  rv_run enter
  refine .done ⟨rfl, rfl, fun j mem => ?_, changes, words⟩
  rw [← regs j mem]
  simp only [wordRegs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> rfl

end BtcLean.Impl.ISA.RV64.GoRipemd160
