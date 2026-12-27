import BtcLean.Impl.ISA.X86.Chain.CheckBlock
import BtcLean.Impl.ISA.X86.Chain.CoreModel.CallMemory

/-!
  # The assumptions about CheckBlock on x86-64 can hold together

  The theorem about `CheckBlock` of Core assumes contracts for the outside functions, loaded code
  and a caller that has prepared a call. This module gives one library, one memory and one
  allocator with all of this. The block, the parameters of the network and the requested checks
  are free. So the assumptions do not contradict each other. The objects are those of the model
  for RV64.

  Checked claims:
  * `exists_checkBlock`: all assumptions of `leads_checkBlock` hold at once, for each block of
    at most 4,000,000 bytes. Core accepts no longer message.
  * `runs_checkBlock`: the function returns the verdict of the rule in this memory.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CoreModel

open BtcLean.Consensus (PowParams)
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (TxsAt rootCost)
open BtcLean.Impl.ISA.RV64.Chain.CoreModel (arena_room blockAt blockParts blockParts_below
  blockParts_fit block_flag block_header block_params block_state block_txs coreHeap far_apart
  paramsAt stateAt txCost_le)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {blank : Memory}

/-- The registers of the call. -/
def callRegs (work root : Word) : Nat → Word
  | 1 => work
  | 2 => BitVec.ofNat 64 paramsAt
  | 4 => entryAt
  | 6 => stateAt
  | 7 => BitVec.ofNat 64 blockAt
  | 8 => root
  | _ => 0

/-- All outside functions of `CheckBlock` are in the library. -/
theorem model_checkBlock : CheckBlock.BlockCover rights (modelLibrary blank) (coreHeap blank) where
  pairs := model_covers .pairs
  heaps := model_covers .heap
  texts := model_covers .text
  orders := model_covers .compare
  trees := model_covers .tree
  hasher := model_covers .sha
  makers := model_covers .makers

private theorem model_site {x : PowParams} {b : BtcLean.Block} (work root : Word)
    (small : b.size ≤ 4000000) (limit : x.powLimit < 2 ^ 256) (positive : 0 < x.targetSpacing)
    (whole : x.targetSpacing ≤ x.targetTimespan) (short : x.targetTimespan < 2 ^ 60) :
    CheckBlock.Site rights (coreHeap (first (blockParts x b))) x b (callRegs work root)
      (first (blockParts x b)) := by
  have fit := blockParts_fit (x := x) small
  have placed := first_placed fit
  have ⟨params, unsigned⟩ := block_params placed limit positive whole short
  have stripped := b.strippedSize_le_size
  have count := b.length_le_strippedSize
  have gap1 : Apart (entryAt - 16744#64, 16752) (BitVec.ofNat 64 blockAt + 104#64, 3) :=
    call_apart (d := 16744) (by decide) rfl (by decide)
  have gap2 : Apart (stateAt, 72) (BitVec.ofNat 64 blockAt + 104#64, 3) :=
    far_apart (by decide) (by decide) (by decide)
  have gap3 : Apart (entryAt - 16744#64, 16752) (stateAt, 72) :=
    call_apart (d := 16744) (by decide) rfl (by decide)
  exact {
    link := call_link (blockParts_below small)
    df := by change (0#64).getLsbD 0 = false; rfl
    stack := call_stack (d := 16744) (by decide) (by decide)
    top := call_top
    stackTaken := call_taken (d := 16744) (by decide)
    header := block_header placed
    txs := block_txs small placed
    passed := block_flag placed (o := 0) (by decide)
    rooted := block_flag placed (o := 2) (by decide)
    flagGap := gap1
    flagState := gap2
    params := params
    unsigned := unsigned
    state := block_state placed
    stateGap := gap3
    headerTexts := literals (t := (coreAMD64HeaderTextsBase, coreAMD64HeaderTexts)) fit 8 rfl
    rootTexts := literals (t := (coreAMD64RootTextsBase, coreAMD64RootTexts)) fit 12 rfl
    txTexts := constant (t := (coreAMD64TransactionTextsBase, coreAMD64TransactionTexts)) fit 3 rfl
    repeated := constant (t := (coreAMD64RepeatedTextBase, coreAMD64RepeatedText)) fit 2 rfl
    texts := literals (t := (coreAMD64BlockTextsBase, coreAMD64BlockTexts)) fit 0 rfl
    format :=
      literals (t := (coreAMD64TransactionFormatBase, coreAMD64TransactionFormat)) fit 13 rfl
    few := by unfold largeLimit; omega
    small := by omega }

/-- All assumptions of the theorem about `CheckBlock` hold together. -/
theorem exists_checkBlock (x : PowParams) (b : BtcLean.Block) (work root : Word)
    (small : b.size ≤ 4000000) (limit : x.powLimit < 2 ^ 256) (positive : 0 < x.targetSpacing)
    (whole : x.targetSpacing ≤ x.targetTimespan) (short : x.targetTimespan < 2 ^ 60) :
    ∃ (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
      (m : Memory), r 1 = work ∧ r 8 = root ∧ Host p lib fs ∧ HeaderCode p m ∧
        CheckBlock.BlockCover p lib H ∧ CheckBlock.Site p H x b r m ∧
        ∃ k, H.room m (k + CheckBlock.checkCost b) := by
  have fit := blockParts_fit (x := x) small
  have stripped := b.strippedSize_le_size
  have count := b.length_le_strippedSize
  have cost := txCost_le b
  refine ⟨rights, modelLibrary (first (blockParts x b)), coreHeap (first (blockParts x b)), thread,
    callRegs work root, first (blockParts x b), rfl, rfl, model_host,
    ⟨headers_linked fit, uints_linked fit, blocks_linked fit, hashers_linked fit⟩,
    model_checkBlock, model_site work root small limit positive whole short, 0, arena_room ?_⟩
  unfold CheckBlock.checkCost rootCost units
  omega

/-- `CheckBlock` returns the verdict of the rule in this memory. RAX is one exactly if the block
passes the requested checks. -/
theorem runs_checkBlock (x : PowParams) (b : BtcLean.Block) (work root : Word)
    (small : b.size ≤ 4000000) (limit : x.powLimit < 2 ^ 256) (positive : 0 < x.targetSpacing)
    (whole : x.targetSpacing ≤ x.targetTimespan) (short : x.targetTimespan < 2 ^ 60) :
    ∃ (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
      (m : Memory), r 1 = work ∧ r 8 = root ∧ TxsAt (user p) (r 7 + 80#64) b.txs.val m ∧
      ∀ f, Leads p lib ⟨coreAMD64CheckBlockBase, r, f, m, fs⟩
        (Handed H ⟨coreAMD64CheckBlockBase, r, f, m, fs⟩ (CheckBlock.touched r)
          fun q _ => q 0 = 1#64 ↔ CheckBlock.Wanted x b r) := by
  obtain ⟨p, lib, H, fs, r, m, one, two, host, code, cover, site, room⟩ :=
    exists_checkBlock x b work root small limit positive whole short
  refine ⟨p, lib, H, fs, r, m, one, two, site.txs, fun f =>
    (leads_checkBlock host code cover site room).mono fun t done => ?_⟩
  refine ⟨done.toBack, done.keeps, ?_⟩
  obtain ⟨_, _, ⟨wanted, value, _⟩ | ⟨code, blamed, value, _⟩⟩ := done.out
  · exact iff_of_true value wanted
  · exact iff_of_false (by rw [value]; decide) blamed.not_wanted

end BtcLean.Impl.ISA.X86.Chain.CoreModel
