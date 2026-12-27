import BtcLean.Impl.ISA.RV64.Chain.MerkleRoot
import BtcLean.Impl.ISA.X86.Chain.MerkleFrame.MerkleCover
import BtcLean.Impl.ISA.X86.Chain.MerkleRound

/-!
  # The rounds of Core's `ComputeMerkleRoot` on x86-64

  Each round replaces the hashes in the vector by the next level.

  Checked claims:
  * `leads_paddedLevel`: the level has an even number of hashes behind the first part of a round,
    and the next level is the same.
  * `leads_merkleLevels`: the rounds end with one hash, the root.
  * `leads_merkleBottom`: the same from the start of the function, for any number of hashes.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean BtcLean.Merkle BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Level Row offsets_ne shown_slice scanned scanned_step root_step
  few_flag Level.start row_count)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs v b c : Word}
  {n cap size : Nat} {m heap : Memory} {r u : Nat → Word} {g : Flags} {xs : List Hash256}
  {f : Bool}

/-- The rounds are over. The vector holds at most one hash, the root. -/
def MerkleBottom (p : Permissions) (H : Heap (UserData p)) (fs v b : Word) (n cap : Nat)
    (r : Nat → Word) (m : Memory) (xs : List Hash256) (f : Bool) (u : Nat → Word)
    (heap : Memory) : Prop :=
  ∃ c size ys f', MerkleStage p H fs v b n cap r m c size ys f' u heap ∧ ys.length ≤ 1 ∧
    u 8 = c ∧ u 13 = c + BitVec.ofNat 64 (32 * ys.length) ∧
    (computeMerkleRoot ys).1 = (computeMerkleRoot xs).1 ∧
    (r 2 ≠ 0#64 → f' = (f || (computeMerkleRoot xs).2))

set_option maxRecDepth 65536 in
/-- An odd level gets its last hash twice, in the same block or in a larger one. -/
theorem leads_oddLevel (host : Host p lib fs) (site : MerkleSite p H v b n cap r m)
    (heaps : lib.Covers (heapLibrary (native H))) (room : ∃ j, H.room m (j + units (64 * n)))
    (some : 1 < xs.length) (odd : xs.length % 2 = 1)
    (stage : MerkleStage p H fs v b n cap r m c size xs f u heap) (u3 : u 3 = 1#64)
    (u8 : u 8 = c) (u9 : u 9 = BitVec.ofNat 64 (32 * xs.length))
    (u11 : u 11 = BitVec.ofNat 64 xs.length)
    (u13 : u 13 = c + BitVec.ofNat 64 (32 * xs.length)) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 317#64, u, g, heap, fs⟩
      (Reached (coreAMD64ComputeMerkleRootBase + 112#64) fs
        (MerklePadded p H fs v b n cap r m xs f)) := by
  have fit := stage.level.row.fit
  by_cases place : xs.length < size
  · exact leads_append host site some odd place stage u3 u13
  obtain rfl : size = xs.length := by omega
  have full := stage.level.row.full
  have code' := stage.saved.code .computeMerkleRoot
  have vector := site.vector
  have u14 := stage.regs.u14
  x_run code' 448
  exact leads_grow host site heaps room some odd stage u3 u8 u9 u11 u13

/-- The first part of a round. -/
theorem leads_paddedLevel (host : Host p lib fs) (site : MerkleSite p H v b n cap r m)
    (heaps : lib.Covers (heapLibrary (native H))) (room : ∃ j, H.room m (j + units (64 * n)))
    (some : 1 < xs.length) (now : MerkleRound p H fs v b n cap r m xs f u heap) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 210#64, u, g, heap, fs⟩
      (Reached (coreAMD64ComputeMerkleRootBase + 112#64) fs
        (MerklePadded p H fs v b n cap r m xs (scanned (r 2) f xs))) := by
  obtain ⟨u3, ⟨c, size, ⟨saved, level, regs⟩, u8, u13⟩, u9, u11, u6⟩ := now
  have fit := level.row.fit
  have own := shown_slice level.row.own.toShown (o := 0) (k := 32 * xs.length) (by omega)
  rw [BitVec.add_zero] at own
  have limit : 32 * xs.length < 2 ^ 63 := Nat.lt_of_le_of_lt level.short (by decide)
  refine (leads_scan saved.code own some limit level.row.row u3 u8 u11 u6 regs.u15).bind ?_
  rintro ⟨_, q, g, _, seg⟩ ⟨pc, same, tls, keeps, flag⟩
  dsimp only at pc same tls keeps flag
  subst pc same tls
  have old {k : Nat} (mem : k ∈ roundKept) : q k = u k := keeps k mem
  have forward : Forward q := by
    have q48 := old (k := 48) (by decide)
    have df := regs.df
    x_fact
  have regs' : MerkleRegs v (scanned (r 2) f xs) r q :=
    ⟨(old (by decide)).trans regs.u4, (old (by decide)).trans regs.u5,
      (old (by decide)).trans regs.u12, (old (by decide)).trans regs.u14, regs.u5 ▸ flag, forward⟩
  have q3 := (old (by decide)).trans u3
  have q8 := (old (by decide)).trans u8
  rcases Nat.mod_two_eq_zero_or_one xs.length with even | odd
  · rw [ite_eq_left even]
    exact leads_even site even ⟨saved, level, regs'⟩ q3 q8
  · rw [ite_eq_right (by omega)]
    exact leads_oddLevel host site heaps room some odd ⟨saved, level, regs'⟩ q3 q8
      ((old (by decide)).trans u9) ((old (by decide)).trans u11) ((old (by decide)).trans u13)

/-- All rounds. -/
theorem leads_merkleLevels (host : Host p lib fs) (site : MerkleSite p H v b n cap r m)
    (cover : MerkleCover p lib H) (room : ∃ j, H.room m (j + units (64 * n)))
    (some : 1 < xs.length) (now : MerkleRound p H fs v b n cap r m xs f u heap) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 210#64, u, g, heap, fs⟩
      (Reached (coreAMD64ComputeMerkleRootBase + 368#64) fs
        (MerkleBottom p H fs v b n cap r m xs f)) := by
  induction size : xs.length using Nat.strong_induction_on generalizing xs f u g heap with
  | _ size ih =>
  subst size
  refine from_there (leads_paddedLevel host site cover.heaps room some now) fun u g heap now => ?_
  refine from_there (leads_nextLevel host site cover.pairs some now) fun u g heap now => ?_
  have first : (computeMerkleRoot (foldLevel xs)).1 = (computeMerkleRoot xs).1 := by
    rw [root_step some]
  by_cases more : 1 < (foldLevel xs).length
  · rw [ite_eq_left more]
    refine (ih _ (by rw [foldLevel_length]; omega) more now rfl).mono ?_
    rintro t ⟨pc, seg, c, size, ys, f', stage, few, u8, u13, root, flag⟩
    exact ⟨pc, seg, c, size, ys, f', stage, few, u8, u13, root.trans first,
      fun asked => (flag asked).trans (scanned_step (r := callView r) asked some)⟩
  · rw [ite_eq_right more]
    obtain ⟨u3, ⟨c, size, stage, u8, u13⟩, u9, u11, u6⟩ := now
    refine reached ⟨c, size, _, _, stage, by omega, u8, u13, first, fun asked => ?_⟩
    rw [← scanned_step (r := callView r) asked some, few_flag more, Bool.or_false]
    rfl

set_option maxRecDepth 65536 in
/-- The function up to the results. -/
theorem leads_merkleBottom (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (site : MerkleSite p H v b n cap r m) (cover : MerkleCover p lib H)
    (room : ∃ j, H.room m (j + units (64 * n))) (row : Row (user p) H v b cap xs m)
    (size : xs.length = n) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase, r, g, m, fs⟩
      (Reached (coreAMD64ComputeMerkleRootBase + 368#64) fs
        (MerkleBottom p H fs v b n cap r m xs false)) := by
  have code' := code .computeMerkleRoot
  have ⟨guard, guardFixed, _, _, _⟩ := host
  have stack := site.stack
  have vector := site.vector
  have one := site.one
  have df := site.df
  have small := site.small
  have r6 := site.r6
  have first := row.first
  have last := row.last
  have level (heap : Memory) (old : Changes [(r 4 - 4312#64, 4320)] m heap) :
      Level (user p) H v b n cap (callView r) m b cap xs heap :=
    .start site.view row size (view_stack ▸ old)
  have limit : 32 * xs.length < 2 ^ 63 := by unfold largeLimit at small; omega
  x_run code' 210 365
  rw [BitVec.add_comm b, BitVec.add_sub_cancel, BitVec.add_comm _ b, row_count limit,
    toNat_small (by omega)]
  refine leads_pause (known := fun heap => InsertSaved p fs r m heap ∧
    Changes [(r 4 - 4312#64, 4320)] m heap) ⟨?_, by region⟩ ?_
  · constructor <;> x_fact
  rintro heap ⟨saved, old⟩
  have code' := saved.code .computeMerkleRoot
  refine leads_branch (fun few => ?_) fun some => ?_
  · x_run code' 368
    refine reached ⟨b, cap, xs, false, ⟨saved, level heap old, ?_⟩, by omega, by x_fact,
      by x_fact, rfl, fun _ => (few_flag (by omega)).symm⟩
    constructor <;> x_fact
    rfl
  · x_run code' 210
    refine leads_merkleLevels host site cover room (by omega)
      ⟨by x_fact, ⟨b, cap, ⟨saved, level heap old, ?_⟩, by x_fact, by x_fact⟩, by x_fact,
        by x_fact, by x_fact⟩
    constructor <;> x_fact
    rfl

end BtcLean.Impl.ISA.X86.Chain
