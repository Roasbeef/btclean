import BtcLean.Impl.ISA.RV64.Chain.CoreModel.RunsCheckWitness
import BtcLean.Impl.ISA.X86.Chain.CheckWitness
import BtcLean.Impl.ISA.X86.Chain.CoreModel.CallMemory

/-!
  # The assumptions about CheckWitnessMalleation on x86-64 can hold together

  As in `RunsCheckBlock`, one library, one memory and one allocator satisfy all assumptions of
  the theorem. The block, its height and the activation height of the rule are free.

  Checked claims:
  * `exists_checkWitness`: all assumptions of `leads_checkWitness` hold at once.
  * `runs_checkWitness`: the function returns the verdict of the rule in this memory.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (TxsAt)
open BtcLean.Impl.ISA.RV64.Chain.CoreModel (Fits arena_room blockAt block_flag block_state
  block_txs bodyParts bodyParts_below bodyParts_fit coreHeap far_apart few_outputs root_room
  stateAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {b : BtcLean.Block} {segwit height : Nat}

/-- The registers of the call. -/
def witnessRegs (segwit height : Nat) : Nat → Word
  | 2 => stateAt
  | 4 => entryAt
  | 6 => if segwit ≤ height then 1 else 0
  | 7 => BitVec.ofNat 64 blockAt
  | _ => 0

/-- The outside functions of `CheckWitnessMalleation` are in the library. -/
theorem model_checkWitness {blank : Memory} :
    CheckWitness.WitnessCover rights (modelLibrary blank) (coreHeap blank) where
  pairs := model_covers .pairs
  heaps := model_covers .heap
  texts := model_covers .text
  hasher := model_covers .sha
  makers := model_covers .makers

private theorem model_site (small : b.size ≤ 4000000)
    (spends : ∀ tx ∈ b.txs.val.head?, tx.body.inputs.val ≠ [])
    (fit : Fits (bodyParts b ++ [])) :
    CheckWitness.Site rights (coreHeap (first (bodyParts b ++ []))) segwit height b
      (witnessRegs segwit height) (first (bodyParts b ++ [])) := by
  have placed := first_placed fit
  have gap1 : Apart (entryAt - 16728#64, 16736) (BitVec.ofNat 64 blockAt + 105#64, 1) :=
    call_apart (d := 16728) (by decide) rfl (by decide)
  have gap2 : Apart (stateAt, 72) (BitVec.ofNat 64 blockAt + 105#64, 1) :=
    far_apart (by decide) (by decide) (by decide)
  have gap3 : Apart (entryAt - 16728#64, 16736) (stateAt, 72) :=
    call_apart (d := 16728) (by decide) rfl (by decide)
  exact {
    link := call_link (bodyParts_below small nofun)
    df := by change (0#64).getLsbD 0 = false; rfl
    stack := call_stack (d := 16728) (by decide) (by decide)
    top := call_top
    stackTaken := call_taken (d := 16728) (by decide)
    txs := block_txs small placed
    flag := block_flag placed (o := 1) (by decide)
    flagGap := gap1
    wanted := by
      change BitVec.setWidth 8 (if segwit ≤ height then 1#64 else 0#64) ≠ 0#8 ↔ _
      split <;> simp [*]
    state := block_state placed
    stateGap := gap3
    flagState := gap2
    texts := literals (t := (coreAMD64CommitmentTextsBase, coreAMD64CommitmentTexts)) fit 3 rfl
    formats :=
      literals (t := (coreAMD64CommitmentFormatsBase, coreAMD64CommitmentFormats)) fit 2 rfl
    few := (root_room small).1
    spends := spends
    short := few_outputs small }

/-- All assumptions of the theorem about `CheckWitnessMalleation` hold together. -/
theorem exists_checkWitness (segwit height : Nat) (b : BtcLean.Block) (small : b.size ≤ 4000000)
    (spends : ∀ tx ∈ b.txs.val.head?, tx.body.inputs.val ≠ []) :
    ∃ (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
      (m : Memory), Host p lib fs ∧ Linked p CoreBlockAMD64.image m ∧
        Linked p hasherImage m ∧ CheckWitness.WitnessCover p lib H ∧
        CheckWitness.Site p H segwit height b r m ∧
        ∃ k, H.room m (k + CheckWitness.checkCost b) := by
  have fit : Fits (bodyParts b ++ []) := bodyParts_fit small .nil (by simp)
  refine ⟨rights, modelLibrary (first (bodyParts b ++ [])), coreHeap (first (bodyParts b ++ [])),
    thread, witnessRegs segwit height, first (bodyParts b ++ []), model_host, blocks_linked fit,
    hashers_linked fit, model_checkWitness, model_site small spends fit, 0, arena_room ?_⟩
  have := (root_room small).2
  unfold CheckWitness.checkCost
  omega

/-- `CheckWitnessMalleation` returns the verdict of the rule in this memory. RAX is one exactly if
the block passes. -/
theorem runs_checkWitness (segwit height : Nat) (b : BtcLean.Block) (small : b.size ≤ 4000000)
    (spends : ∀ tx ∈ b.txs.val.head?, tx.body.inputs.val ≠ []) :
    ∃ (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
      (m : Memory), ((r 6).setWidth 8 ≠ 0#8 ↔ segwit ≤ height) ∧
      TxsAt (user p) (r 7 + 80#64) b.txs.val m ∧
      ∀ f, Leads p lib ⟨coreAMD64CheckWitnessMalleationBase, r, f, m, fs⟩
        (Handed H ⟨coreAMD64CheckWitnessMalleationBase, r, f, m, fs⟩ (CheckWitness.touched r)
          fun q _ => q 0 = 1#64 ↔ b.WitnessMalleationChecked segwit height) := by
  obtain ⟨p, lib, H, fs, r, m, host, code, hasher, cover, site, room⟩ :=
    exists_checkWitness segwit height b small spends
  refine ⟨p, lib, H, fs, r, m, site.wanted, site.txs, fun f =>
    (leads_checkWitness host code hasher cover site room).mono fun t done => ?_⟩
  refine ⟨done.toBack, done.keeps, ?_⟩
  obtain ⟨_, _, ⟨rule, value, _⟩ | ⟨rule, value, _⟩⟩ := done.out
  · exact iff_of_true value rule
  · exact iff_of_false (by rw [value]; decide) rule

end BtcLean.Impl.ISA.X86.Chain.CoreModel
