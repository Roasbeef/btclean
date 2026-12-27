import BtcLean.Impl.ISA.RV64.Chain.ContextualCheckBlock
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.ContextMemory
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.RunsCheckWitness

/-!
  # The assumptions about ContextualCheckBlock can hold together

  The theorem about `ContextualCheckBlock` of Core assumes contracts for the outside functions,
  loaded code and a caller that has prepared a call. This module gives one library, one memory
  and one allocator with all of this. The block, the chain below it and the parameters of the
  network are free. So the assumptions do not contradict each other.

  Checked claims:
  * `exists_contextualCheckBlock`: all assumptions of `leads_contextualCheckBlock` hold at once,
    for each block of at most 4,000,000 bytes with a coinbase that has an input, and each chain
    of at most 8,000,000 headers. Core accepts no longer message.
  * `runs_contextualCheckBlock`: the function returns the verdict of the four rules in this
    memory.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {b : BtcLean.Block} {xs : List BlockHeader} {P : ChainParams}

/-- The registers of the call. -/
def contextRegs (tip : Word) : Nat → Word
  | 2 => stackAt
  | 10 => BitVec.ofNat 64 blockAt
  | 11 => stateAt
  | 12 => BitVec.ofNat 64 contextManager
  | 13 => tip
  | _ => 0

/-- The outside functions of `ContextualCheckBlock` are in the library. -/
theorem model_contextualCheckBlock {blank : Memory} :
    ContextBlock.Cover access (modelLibrary blank) (coreHeap blank) (plainStream access) where
  toCover := model_checkWitness
  moves := model_covers .moves
  streams := model_covers .streams

private theorem model_site (small : b.size ≤ 4000000) (few : xs.length ≤ 8000000)
    (some : b.txs.val ≠ []) (spends : ∀ tx ∈ b.txs.val.head?, tx.body.inputs.val ≠ [])
    (genesis : xs = [] → 0 < P.scriptFlags.checkSequenceVerifyHeight)
    (one : P.bip34Height < 2 ^ 31) (two : P.scriptFlags.checkSequenceVerifyHeight < 2 ^ 31)
    (three : P.scriptFlags.segwitHeight < 2 ^ 31) (fit : Fits (contextParts P xs b)) :
    ContextBlock.Site access (coreHeap (first (contextParts P xs b))) P (BitVec.ofNat 64 paramsAt)
      (branchOf xs) b (contextRegs (branchOf xs).tip) (first (contextParts P xs b)) := by
  have flagAt : (BitVec.ofNat 64 blockAt + 105#64).toNat = 2147483649 := by decide
  have state : stateAt.toNat = 4294967296 := by decide
  have bound : high = 2147483648 := by decide
  have top : (stackAt - 17488#64).toNat = 8589917104 := by decide
  have stack : Owned access.readable access.writable 16 (stackAt - 17488#64, 17488) :=
    owned_high (by rw [top]) (by rw [top, bound]; decide) (by rw [top]; decide)
  have taken : (coreHeap (first (contextParts P xs b))).Owned (first (contextParts P xs b))
      (stackAt - 17488#64) 17488 := arena_owned (by rw [top]; decide)
  have flag := block_flag (P := CheckWitness.Committed b) fit (o := 1) (by decide)
  rw [← flags_at 1 (by decide)] at flag
  have gap1 : Apart (stackAt - 17488#64, 17488) (BitVec.ofNat 64 blockAt + 105#64, 1) :=
    far_apart (by omega) (by omega) (by omega)
  have gap2 : Apart (stateAt, 72) (BitVec.ofNat 64 blockAt + 105#64, 1) :=
    far_apart (by omega) (by omega) (by omega)
  have gap3 : Apart (stackAt - 17488#64, 17488) (stateAt, 72) :=
    far_apart (by omega) (by omega) (by omega)
  have stripped := b.strippedSize_le_size
  exact {
    link := rfl
    stack := stack
    stackTaken := taken
    header := block_header fit
    txs := block_txs small fit
    flag := flag
    flagGap := gap1
    manager := context_manager small few one two three
    tip := rfl
    branch := context_branch small few
    low := by rw [branchOf_length]; omega
    first := fun none => genesis (by rw [← branchOf_headers (xs := xs), none]; rfl)
    state := block_state fit
    stateGap := gap3
    flagState := gap2
    finality := constant (t := (coreRV64FinalityTextsBase, coreRV64FinalityTexts)) fit 7 rfl
    texts := constant (t := (coreRV64ContextTextsBase, coreRV64ContextTexts)) fit 8 rfl
    commitment := constant (t := (coreRV64CommitmentTextsBase, coreRV64CommitmentTexts)) fit 5 rfl
    inverses := ⟨constant (t := (coreRV64PerInputBase, coreRV64PerInput)) fit 0 rfl,
      constant (t := (coreRV64PerOutputBase, coreRV64PerOutput)) fit 1 rfl,
      constant (t := (coreRV64PerItemBase, coreRV64PerItem)) fit 2 rfl⟩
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
    ∃ (p : Permissions) (lib : Library) (H : Heap (Data p)) (M : StreamModel p) (cell a : Word)
      (r : Nat → Word) (m : Memory), Host p lib cell m ∧ Linked p CoreBlockRV64.image m ∧
        Linked p CoreHeaderRV64.image m ∧ Linked p hasherImage m ∧ ContextBlock.Cover p lib H M ∧
        ContextBlock.Site p H P a (branchOf xs) b r m ∧
        ∃ k, H.room m (k + ContextBlock.contextCost b) := by
  have fit := contextParts_fit (P := P) small few
  refine ⟨access, modelLibrary (first (contextParts P xs b)),
    coreHeap (first (contextParts P xs b)), plainStream access, guard, BitVec.ofNat 64 paramsAt,
    contextRegs (branchOf xs).tip, first (contextParts P xs b),
    host fit (fun _ _ => coreLibrary_frozen arena_allocator) (model_covers .bytes),
    blocks_linked fit, headers_linked fit, hashers_linked fit, model_contextualCheckBlock,
    model_site small few some spends genesis one two three fit, 0, arena_room ?_⟩
  have := (root_room small).2
  unfold ContextBlock.contextCost CheckWitness.checkCost
  omega

/-- `ContextualCheckBlock` returns the verdict of the four rules in this memory. A0 is one exactly
if the block may stand on top of the chain. -/
theorem runs_contextualCheckBlock (P : ChainParams) (xs : List BlockHeader) (b : BtcLean.Block)
    (small : b.size ≤ 4000000) (few : xs.length ≤ 8000000) (some : b.txs.val ≠ [])
    (spends : ∀ tx ∈ b.txs.val.head?, tx.body.inputs.val ≠ [])
    (genesis : xs = [] → 0 < P.scriptFlags.checkSequenceVerifyHeight)
    (one : P.bip34Height < 2 ^ 31) (two : P.scriptFlags.checkSequenceVerifyHeight < 2 ^ 31)
    (three : P.scriptFlags.segwitHeight < 2 ^ 31) :
    ∃ (p : Permissions) (lib : Library) (H : Heap (Data p)) (r : Nat → Word) (m : Memory),
      HeaderAt p (r 10) b.header m ∧ TxsAt p (r 10 + 80#64) b.txs.val m ∧
      r 13 = (branchOf xs).tip ∧ BranchAt p (branchOf xs) m ∧
      Leads p lib ⟨coreRV64ContextualCheckBlockBase, r, m⟩
        (Handed H ⟨coreRV64ContextualCheckBlockBase, r, m⟩ (ContextBlock.touched r) fun q _ =>
          q 10 = 1#64 ↔ (blockFinalityRule P).Holds (xs.length, xs, b) ∧
            (coinbaseHeightRule P).Holds (xs.length, b) ∧
            b.WitnessMalleationChecked P.scriptFlags.segwitHeight xs.length ∧
            b.WeightWithinLimit) := by
  obtain ⟨p, lib, H, M, cell, a, r, m, host, code, headers, hasher, cover, site, room⟩ :=
    exists_contextualCheckBlock P xs b small few some spends genesis one two three
  refine ⟨p, lib, H, r, m, site.header, site.txs, site.tip, site.branch,
    (leads_contextualCheckBlock host code headers hasher cover site room).mono fun t done => ?_⟩
  refine ⟨done.toBack, done.keeps, ?_⟩
  obtain ⟨_, _, last⟩ := done.out
  unfold ContextBlock.Accepted at last
  rw [branchOf_length, branchOf_headers] at last
  rcases last with ⟨rules, value, _⟩ | ⟨rules, value, _⟩
  · exact iff_of_true value rules
  · exact iff_of_false (by rw [value]; decide) rules

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
