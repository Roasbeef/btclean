import BtcLean.Impl.ISA.RV64.Chain.CheckBlock
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.BlockMemory

/-!
  # The assumptions about CheckBlock can hold together

  The theorem about `CheckBlock` of Core assumes contracts for the outside functions, loaded code
  and a caller that has prepared a call. This module gives one library, one memory and one
  allocator with all of this. The block, the parameters of the network and the requested checks
  are free. So the assumptions do not contradict each other.

  Checked claims:
  * `exists_checkBlock`: all assumptions of `leads_checkBlock` hold at once, for each block of
    at most 4,000,000 bytes. Core accepts no longer message.
  * `runs_checkBlock`: the function returns the verdict of the rule in this memory.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Consensus (PowParams)
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {blank : Memory}

/-- The library of the model. Its clock shows zero. -/
abbrev modelLibrary (blank : Memory) : Library := coreLibrary (coreHeap blank) (· = 0)

/-- It meets each contract. -/
theorem model_covers (k : Part) :
    (modelLibrary blank).Covers (k.library (coreHeap blank) (· = 0)) :=
  coreLibrary_covers (shows := (· = 0)) (now := 0) arena_allocator rfl (by decide) k

/-- The registers of the call. -/
def callRegs (work root : Word) : Nat → Word
  | 2 => stackAt
  | 10 => BitVec.ofNat 64 blockAt
  | 11 => stateAt
  | 12 => BitVec.ofNat 64 paramsAt
  | 13 => work
  | 14 => root
  | _ => 0

/-- All outside functions of `CheckBlock` are in the library. -/
theorem model_checkBlock : CheckBlock.Cover access (modelLibrary blank) (coreHeap blank) where
  compare := model_covers .compare
  pairs := model_covers .pairs
  heaps := model_covers .heap
  texts := model_covers .text
  moves := model_covers .moves
  trees := model_covers .tree
  hasher := model_covers .sha
  makers := model_covers .makers

private theorem apart {a b : Word} {n k : Nat} (first : a.toNat + n ≤ 2 ^ 63)
    (second : b.toNat + k ≤ 2 ^ 63) (gap : a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat) :
    Apart (a, n) (b, k) := by
  intro y one two
  have one : (y - a).toNat < n := one
  have two : (y - b).toNat < k := two
  bv_omega

private theorem flags_at (o : Nat) (lt : o < 8) :
    BitVec.ofNat 64 blockAt + BitVec.ofNat 64 (104 + o) = BitVec.ofNat 64 (high + o) := by
  interval_cases o <;> decide

private theorem stack_at : (stackAt - 16752#64).toNat = 8589917840 := by decide

private theorem model_site {x : PowParams} {b : BtcLean.Block} (work root : Word)
    (small : b.size ≤ 4000000) (limit : x.powLimit < 2 ^ 256) (positive : 0 < x.targetSpacing)
    (whole : x.targetSpacing ≤ x.targetTimespan) (short : x.targetTimespan < 2 ^ 60) :
    CheckBlock.Site access (coreHeap (first (blockParts x b))) x b (callRegs work root)
      (first (blockParts x b)) := by
  have fit := blockParts_fit (x := x) small
  have ⟨params, unsigned⟩ := block_params (b := b) small limit positive whole short
  have stripped := b.strippedSize_le_size
  have count := b.length_le_strippedSize
  have flagsAt : (BitVec.ofNat 64 blockAt + 104#64).toNat = 2147483648 := by decide
  have state : stateAt.toNat = 4294967296 := by decide
  have bound : high = 2147483648 := by decide
  have top := stack_at
  have stack : Owned access.readable access.writable 16 (stackAt - 16752#64, 16752) :=
    owned_high (by rw [top]) (by rw [top, bound]; decide) (by rw [top]; decide)
  have taken : (coreHeap (first (blockParts x b))).Owned (first (blockParts x b))
      (stackAt - 16752#64) 16752 := arena_owned (by rw [top]; decide)
  have passed := block_flag (x := x) (P := CheckBlock.Passed x b) small (o := 0) (by decide)
  have rooted := block_flag (x := x) (P := b.MerkleChecked) small (o := 2) (by decide)
  rw [← flags_at 0 (by decide)] at passed
  rw [← flags_at 2 (by decide)] at rooted
  have gap1 : Apart (stackAt - 16752#64, 16752) (BitVec.ofNat 64 blockAt + 104#64, 3) :=
    apart (by omega) (by omega) (by omega)
  have gap2 : Apart (stateAt, 72) (BitVec.ofNat 64 blockAt + 104#64, 3) :=
    apart (by omega) (by omega) (by omega)
  have gap3 : Apart (stackAt - 16752#64, 16752) (stateAt, 72) :=
    apart (by omega) (by omega) (by omega)
  exact {
    link := rfl
    stack := stack
    stackTaken := taken
    header := block_header small
    txs := block_txs small
    passed := passed
    rooted := rooted
    flagGap := gap1
    flagState := gap2
    params := params
    unsigned := unsigned
    state := block_state small
    stateGap := gap3
    headerTexts := constant (t := (coreRV64HeaderTextsBase, coreRV64HeaderTexts)) fit 10 rfl
    rootTexts := constant (t := (coreRV64RootTextsBase, coreRV64RootTexts)) fit 4 rfl
    txTexts :=
      constant (t := (coreRV64TransactionTextsBase, coreRV64TransactionTexts)) fit 9 rfl
    texts := constant (t := (coreRV64BlockTextsBase, coreRV64BlockTexts)) fit 6 rfl
    inverses := ⟨constant (t := (coreRV64PerInputBase, coreRV64PerInput)) fit 0 rfl,
      constant (t := (coreRV64PerOutputBase, coreRV64PerOutput)) fit 1 rfl,
      constant (t := (coreRV64PerItemBase, coreRV64PerItem)) fit 2 rfl⟩
    money := constant (t := (coreRV64MaxMoneyBase, coreRV64MaxMoney)) fit 3 rfl
    few := by unfold largeLimit; omega
    small := by omega }

/-- All assumptions of the theorem about `CheckBlock` hold together. -/
theorem exists_checkBlock (x : PowParams) (b : BtcLean.Block) (work root : Word)
    (small : b.size ≤ 4000000) (limit : x.powLimit < 2 ^ 256) (positive : 0 < x.targetSpacing)
    (whole : x.targetSpacing ≤ x.targetTimespan) (short : x.targetTimespan < 2 ^ 60) :
    ∃ (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (r : Nat → Word)
      (m : Memory), r 13 = work ∧ r 14 = root ∧ Host p lib cell m ∧ HeaderCode p m ∧
        CheckBlock.Cover p lib H ∧ CheckBlock.Site p H x b r m ∧
        ∃ k, H.room m (k + CheckBlock.checkCost b) := by
  have fit := blockParts_fit (x := x) small
  have stripped := b.strippedSize_le_size
  have count := b.length_le_strippedSize
  have cost := txCost_le b
  refine ⟨access, modelLibrary (first (blockParts x b)), coreHeap (first (blockParts x b)), guard,
    callRegs work root, first (blockParts x b), rfl, rfl,
    host fit (fun _ _ => coreLibrary_frozen arena_allocator) (model_covers .bytes),
    ⟨headers_linked fit, uints_linked fit, blocks_linked fit, hashers_linked fit⟩,
    model_checkBlock, model_site work root small limit positive whole short, 0, arena_room ?_⟩
  unfold CheckBlock.checkCost rootCost units
  omega

/-- `CheckBlock` returns the verdict of the rule in this memory. A0 is one exactly if the block
passes the requested checks. -/
theorem runs_checkBlock (x : PowParams) (b : BtcLean.Block) (work root : Word)
    (small : b.size ≤ 4000000) (limit : x.powLimit < 2 ^ 256) (positive : 0 < x.targetSpacing)
    (whole : x.targetSpacing ≤ x.targetTimespan) (short : x.targetTimespan < 2 ^ 60) :
    ∃ (p : Permissions) (lib : Library) (H : Heap (Data p)) (r : Nat → Word) (m : Memory),
      r 13 = work ∧ r 14 = root ∧ TxsAt p (r 10 + 80#64) b.txs.val m ∧
      Leads p lib ⟨coreRV64CheckBlockBase, r, m⟩ (Handed H ⟨coreRV64CheckBlockBase, r, m⟩
        (CheckBlock.touched r) fun q _ => q 10 = 1#64 ↔ CheckBlock.Wanted x b r) := by
  obtain ⟨p, lib, H, cell, r, m, one, two, host, code, cover, site, room⟩ :=
    exists_checkBlock x b work root small limit positive whole short
  refine ⟨p, lib, H, r, m, one, two, site.txs,
    (leads_checkBlock host code cover site room).mono fun t done => ?_⟩
  refine ⟨done.toBack, done.keeps, ?_⟩
  obtain ⟨_, _, ⟨wanted, value, _⟩ | ⟨code, blamed, value, _⟩⟩ := done.out
  · exact iff_of_true value wanted
  · exact iff_of_false (by rw [value]; decide) blamed.not_wanted

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
