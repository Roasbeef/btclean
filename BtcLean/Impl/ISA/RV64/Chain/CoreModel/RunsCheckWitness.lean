import BtcLean.Impl.ISA.RV64.Chain.CheckWitness
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.BlockMemory

/-!
  # The assumptions about CheckWitnessMalleation can hold together

  The theorem about `CheckWitnessMalleation` of Core assumes contracts for the outside
  functions, loaded code and a caller that has prepared a call. This module gives one library,
  one memory and one allocator with all of this. The block and the two heights are free. So the
  assumptions do not contradict each other.

  Checked claims:
  * `exists_checkWitness`: all assumptions of `leads_checkWitness` hold at once, for each block of
    at most 4,000,000 bytes whose first transaction has an input. Core accepts no longer message.
  * `runs_checkWitness`: the function returns the verdict of the rule in this memory.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Serialize
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {b : BtcLean.Block} {segwit height : Nat}

/-- The registers of the call. -/
def witnessRegs (segwit height : Nat) : Nat → Word
  | 2 => stackAt
  | 10 => BitVec.ofNat 64 blockAt
  | 11 => if segwit ≤ height then 1 else 0
  | 12 => stateAt
  | _ => 0

/-- The outside functions of `CheckWitnessMalleation` are in the library. -/
theorem model_checkWitness {blank : Memory} :
    CheckWitness.Cover access (modelLibrary blank) (coreHeap blank) where
  compare := model_covers .compare
  pairs := model_covers .pairs
  heaps := model_covers .heap
  texts := model_covers .text
  hasher := model_covers .sha
  makers := model_covers .makers

/-- The first transaction has few outputs. -/
theorem few_outputs (small : b.size ≤ 4000000) :
    ∀ tx ∈ b.txs.val.head?, tx.body.outputs.val.length < 2 ^ 31 := by
  intro tx mem
  have few : tx.body.outputs.val.length ≤ outputsSize tx.body.outputs.val := by
    have := List.length_le_sum_of_one_le (tx.body.outputs.val.map outputSize) fun n mem => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
      unfold outputSize
      omega
    rwa [List.length_map] at this
  have one : tx.body.outputs.val.length ≤ (Codec.encode tx).length := by
    rw [encode_length]
    unfold coreSize
    split <;> omega
  have all := List.single_le_sum (l := b.txs.val.map fun tx => (Codec.encode tx).length)
    (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.mem_of_mem_head? mem))
  have size := b.size_eq
  omega

/-- The merkle tree needs few requests. -/
theorem root_room (small : b.size ≤ 4000000) :
    64 * b.txs.val.length ≤ largeLimit ∧ rootCost b.txs.val.length ≤ 2 ^ 28 := by
  have stripped := b.strippedSize_le_size
  have count := b.length_le_strippedSize
  constructor
  · unfold largeLimit
    omega
  · unfold rootCost units
    omega

private theorem model_site (small : b.size ≤ 4000000)
    (spends : ∀ tx ∈ b.txs.val.head?, tx.body.inputs.val ≠ [])
    (fit : Fits (bodyParts b ++ [])) :
    CheckWitness.Site access (coreHeap (first (bodyParts b ++ []))) segwit height b
      (witnessRegs segwit height) (first (bodyParts b ++ [])) := by
  have flagAt : (BitVec.ofNat 64 blockAt + 105#64).toNat = 2147483649 := by decide
  have state : stateAt.toNat = 4294967296 := by decide
  have bound : high = 2147483648 := by decide
  have top : (stackAt - 16688#64).toNat = 8589917904 := by decide
  have stack : Owned access.readable access.writable 16 (stackAt - 16688#64, 16688) :=
    owned_high (by rw [top]) (by rw [top, bound]; decide) (by rw [top]; decide)
  have taken : (coreHeap (first (bodyParts b ++ []))).Owned (first (bodyParts b ++ []))
      (stackAt - 16688#64) 16688 := arena_owned (by rw [top]; decide)
  have flag := block_flag (P := CheckWitness.Committed b) fit (o := 1) (by decide)
  rw [← flags_at 1 (by decide)] at flag
  have gap1 : Apart (stackAt - 16688#64, 16688) (BitVec.ofNat 64 blockAt + 105#64, 1) :=
    far_apart (by omega) (by omega) (by omega)
  have gap2 : Apart (stateAt, 72) (BitVec.ofNat 64 blockAt + 105#64, 1) :=
    far_apart (by omega) (by omega) (by omega)
  have gap3 : Apart (stackAt - 16688#64, 16688) (stateAt, 72) :=
    far_apart (by omega) (by omega) (by omega)
  exact {
    link := rfl
    stack := stack
    stackTaken := taken
    txs := block_txs small fit
    flag := flag
    flagGap := gap1
    wanted := by
      change (if segwit ≤ height then 1#64 else 0#64) ≠ 0#64 ↔ _
      split <;> simp [*]
    state := block_state fit
    stateGap := gap3
    flagState := gap2
    texts := constant (t := (coreRV64CommitmentTextsBase, coreRV64CommitmentTexts)) fit 5 rfl
    inverses := ⟨constant (t := (coreRV64PerInputBase, coreRV64PerInput)) fit 0 rfl,
      constant (t := (coreRV64PerOutputBase, coreRV64PerOutput)) fit 1 rfl,
      constant (t := (coreRV64PerItemBase, coreRV64PerItem)) fit 2 rfl⟩
    few := (root_room small).1
    spends := spends
    short := few_outputs small }

/-- All assumptions of the theorem about `CheckWitnessMalleation` hold together. -/
theorem exists_checkWitness (segwit height : Nat) (b : BtcLean.Block) (small : b.size ≤ 4000000)
    (spends : ∀ tx ∈ b.txs.val.head?, tx.body.inputs.val ≠ []) :
    ∃ (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (r : Nat → Word)
      (m : Memory), Host p lib cell m ∧ Linked p CoreBlockRV64.image m ∧
        Linked p hasherImage m ∧ CheckWitness.Cover p lib H ∧
        CheckWitness.Site p H segwit height b r m ∧
        ∃ k, H.room m (k + CheckWitness.checkCost b) := by
  have fit : Fits (bodyParts b ++ []) := bodyParts_fit small .nil (by simp)
  refine ⟨access, modelLibrary (first (bodyParts b ++ [])), coreHeap (first (bodyParts b ++ [])),
    guard, witnessRegs segwit height, first (bodyParts b ++ []),
    host fit (fun _ _ => coreLibrary_frozen arena_allocator) (model_covers .bytes),
    blocks_linked fit, hashers_linked fit, model_checkWitness, model_site small spends fit, 0,
    arena_room ?_⟩
  have := (root_room small).2
  unfold CheckWitness.checkCost
  omega

/-- `CheckWitnessMalleation` returns the verdict of the rule in this memory. A0 is one exactly if
the block passes. -/
theorem runs_checkWitness (segwit height : Nat) (b : BtcLean.Block) (small : b.size ≤ 4000000)
    (spends : ∀ tx ∈ b.txs.val.head?, tx.body.inputs.val ≠ []) :
    ∃ (p : Permissions) (lib : Library) (H : Heap (Data p)) (r : Nat → Word) (m : Memory),
      (r 11 ≠ 0#64 ↔ segwit ≤ height) ∧ TxsAt p (r 10 + 80#64) b.txs.val m ∧
      Leads p lib ⟨coreRV64CheckWitnessMalleationBase, r, m⟩
        (Handed H ⟨coreRV64CheckWitnessMalleationBase, r, m⟩ (CheckWitness.touched r) fun q _ =>
          q 10 = 1#64 ↔ b.WitnessMalleationChecked segwit height) := by
  obtain ⟨p, lib, H, cell, r, m, host, code, hasher, cover, site, room⟩ :=
    exists_checkWitness segwit height b small spends
  refine ⟨p, lib, H, r, m, site.wanted, site.txs,
    (leads_checkWitness host code hasher cover site room).mono fun t done => ?_⟩
  refine ⟨done.toBack, done.keeps, ?_⟩
  obtain ⟨_, _, ⟨rule, value, _⟩ | ⟨rule, value, _⟩⟩ := done.out
  · exact iff_of_true value rule
  · exact iff_of_false (by rw [value]; decide) rule

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
