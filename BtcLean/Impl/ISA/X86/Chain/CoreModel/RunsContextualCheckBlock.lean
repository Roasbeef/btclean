import BtcLean.Impl.ISA.RV64.Chain.CoreModel.ContextMemory
import BtcLean.Impl.ISA.X86.Chain.ContextualCheckBlock
import BtcLean.Impl.ISA.X86.Chain.CoreModel.RunsCheckWitness

/-!
  # The assumptions about ContextualCheckBlock on x86-64 can hold together

  As in `RunsCheckBlock`, one library, one memory and one allocator satisfy all assumptions of
  the theorem. The block, the chain below it and the heights at which the rules start are free.

  Checked claims:
  * `exists_contextualCheckBlock`: all assumptions of `leads_contextualCheckBlock` hold at once.
  * `runs_contextualCheckBlock`: the function returns the verdict of the four rules in this
    memory.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CoreModel

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch BranchAt HeaderAt StreamModel TxsAt plainStream)
open BtcLean.Impl.ISA.RV64.Chain.CoreModel (Fits access arena_room blockAt block_flag block_header
  block_state block_txs branchOf branchOf_headers branchOf_length contextManager contextParts
  contextParts_below contextParts_fit context_branch context_manager coreHeap far_apart few_outputs
  paramsAt root_room stateAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {b : BtcLean.Block} {xs : List BlockHeader} {P : ChainParams}

/-- The registers of the call. -/
def contextRegs (tip : Word) : Nat → Word
  | 1 => tip
  | 2 => BitVec.ofNat 64 contextManager
  | 4 => entryAt
  | 6 => stateAt
  | 7 => BitVec.ofNat 64 blockAt
  | _ => 0

/-- The outside functions of `ContextualCheckBlock` are in the library. -/
theorem model_contextualCheckBlock {blank : Memory} :
    ContextBlock.ContextCover rights (modelLibrary blank) (coreHeap blank)
      (plainStream access) where
  toWitnessCover := model_checkWitness
  streams := model_covers .streams

private theorem model_site (small : b.size ≤ 4000000) (few : xs.length ≤ 8000000)
    (some : b.txs.val ≠ []) (spends : ∀ tx ∈ b.txs.val.head?, tx.body.inputs.val ≠ [])
    (genesis : xs = [] → 0 < P.scriptFlags.checkSequenceVerifyHeight)
    (one : P.bip34Height < 2 ^ 31) (two : P.scriptFlags.checkSequenceVerifyHeight < 2 ^ 31)
    (three : P.scriptFlags.segwitHeight < 2 ^ 31) (fit : Fits (contextParts P xs b)) :
    ContextBlock.Site rights (coreHeap (first (contextParts P xs b))) P (BitVec.ofNat 64 paramsAt)
      (branchOf xs) b (contextRegs (branchOf xs).tip) (first (contextParts P xs b)) := by
  have placed := first_placed fit
  have gap1 : Apart (entryAt - 17544#64, 17552) (BitVec.ofNat 64 blockAt + 105#64, 1) :=
    call_apart (d := 17544) (by decide) rfl (by decide)
  have gap2 : Apart (stateAt, 72) (BitVec.ofNat 64 blockAt + 105#64, 1) :=
    far_apart (by decide) (by decide) (by decide)
  have gap3 : Apart (entryAt - 17544#64, 17552) (stateAt, 72) :=
    call_apart (d := 17544) (by decide) rfl (by decide)
  have stripped := b.strippedSize_le_size
  exact {
    link := call_link (contextParts_below small few)
    df := by change (0#64).getLsbD 0 = false; rfl
    stack := call_stack (d := 17544) (by decide) (by decide)
    top := call_top
    stackTaken := call_taken (d := 17544) (by decide)
    header := block_header placed
    txs := block_txs small placed
    flag := block_flag placed (o := 1) (by decide)
    flagGap := gap1
    manager := context_manager placed one two three
    tip := rfl
    branch := context_branch placed few
    low := by rw [branchOf_length]; omega
    first := fun none => genesis (by rw [← branchOf_headers (xs := xs), none]; rfl)
    state := block_state placed
    stateGap := gap3
    flagState := gap2
    finality := literals (t := (coreAMD64FinalityTextBase, coreAMD64FinalityText)) fit 7 rfl
    height := literals (t := (coreAMD64HeightTextBase, coreAMD64HeightText)) fit 9 rfl
    body := literals (t := (coreAMD64BodyTextsBase, coreAMD64BodyTexts)) fit 1 rfl
    texts := literals (t := (coreAMD64CommitmentTextsBase, coreAMD64CommitmentTexts)) fit 3 rfl
    formats :=
      literals (t := (coreAMD64CommitmentFormatsBase, coreAMD64CommitmentFormats)) fit 2 rfl
    few := (root_room small).1
    some := some
    spends := spends
    short := few_outputs small
    small := by unfold Block.weight; omega }

/-- All assumptions of the theorem about `ContextualCheckBlock` hold together. The genesis block
of a network needs an activation height above zero, because it has no median time. -/
theorem exists_contextualCheckBlock (P : ChainParams) (xs : List BlockHeader) (b : BtcLean.Block)
    (small : b.size ≤ 4000000) (few : xs.length ≤ 8000000) (some : b.txs.val ≠ [])
    (spends : ∀ tx ∈ b.txs.val.head?, tx.body.inputs.val ≠ [])
    (genesis : xs = [] → 0 < P.scriptFlags.checkSequenceVerifyHeight)
    (one : P.bip34Height < 2 ^ 31) (two : P.scriptFlags.checkSequenceVerifyHeight < 2 ^ 31)
    (three : P.scriptFlags.segwitHeight < 2 ^ 31) :
    ∃ (p : Permissions) (lib : Library) (H : Heap (UserData p)) (M : StreamModel (user p))
      (fs a : Word) (r : Nat → Word) (m : Memory), Host p lib fs ∧
        Linked p CoreBlockAMD64.image m ∧ Linked p CoreHeaderAMD64.image m ∧
        Linked p hasherImage m ∧ ContextBlock.ContextCover p lib H M ∧
        ContextBlock.Site p H P a (branchOf xs) b r m ∧
        ∃ k, H.room m (k + ContextBlock.contextCost b) := by
  have fit := contextParts_fit (P := P) small few
  refine ⟨rights, modelLibrary (first (contextParts P xs b)),
    coreHeap (first (contextParts P xs b)), plainStream access, thread, BitVec.ofNat 64 paramsAt,
    contextRegs (branchOf xs).tip, first (contextParts P xs b), model_host, blocks_linked fit,
    headers_linked fit, hashers_linked fit, model_contextualCheckBlock,
    model_site small few some spends genesis one two three fit, 0, arena_room ?_⟩
  have := (root_room small).2
  unfold ContextBlock.contextCost CheckWitness.checkCost
  omega

/-- `ContextualCheckBlock` returns the verdict of the four rules in this memory. RAX is one
exactly if the block may stand on top of the chain. -/
theorem runs_contextualCheckBlock (P : ChainParams) (xs : List BlockHeader) (b : BtcLean.Block)
    (small : b.size ≤ 4000000) (few : xs.length ≤ 8000000) (some : b.txs.val ≠ [])
    (spends : ∀ tx ∈ b.txs.val.head?, tx.body.inputs.val ≠ [])
    (genesis : xs = [] → 0 < P.scriptFlags.checkSequenceVerifyHeight)
    (one : P.bip34Height < 2 ^ 31) (two : P.scriptFlags.checkSequenceVerifyHeight < 2 ^ 31)
    (three : P.scriptFlags.segwitHeight < 2 ^ 31) :
    ∃ (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
      (m : Memory), HeaderAt (user p) (r 7) b.header m ∧ TxsAt (user p) (r 7 + 80#64) b.txs.val m ∧
      r 1 = (branchOf xs).tip ∧ BranchAt (user p) (branchOf xs) m ∧
      ∀ f, Leads p lib ⟨coreAMD64ContextualCheckBlockBase, r, f, m, fs⟩
        (Handed H ⟨coreAMD64ContextualCheckBlockBase, r, f, m, fs⟩ (ContextBlock.touched r)
          fun q _ => q 0 = 1#64 ↔ (blockFinalityRule P).Holds (xs.length, xs, b) ∧
            (coinbaseHeightRule P).Holds (xs.length, b) ∧
            b.WitnessMalleationChecked P.scriptFlags.segwitHeight xs.length ∧
            b.WeightWithinLimit) := by
  obtain ⟨p, lib, H, M, fs, a, r, m, host, code, headers, hasher, cover, site, room⟩ :=
    exists_contextualCheckBlock P xs b small few some spends genesis one two three
  refine ⟨p, lib, H, fs, r, m, site.header, site.txs, site.tip, site.branch, fun f =>
    (leads_contextualCheckBlock host code headers hasher cover site room).mono fun t done => ?_⟩
  refine ⟨done.toBack, done.keeps, ?_⟩
  obtain ⟨_, _, last⟩ := done.out
  unfold RV64.Chain.ContextBlock.Accepted at last
  rw [branchOf_length, branchOf_headers] at last
  rcases last with ⟨rules, value, _⟩ | ⟨rules, value, _⟩
  · exact iff_of_true value rules
  · exact iff_of_false (by rw [value]; decide) rules

end BtcLean.Impl.ISA.X86.Chain.CoreModel
