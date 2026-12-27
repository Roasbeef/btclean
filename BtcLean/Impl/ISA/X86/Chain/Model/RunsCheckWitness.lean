import BtcLean.Impl.ISA.X86.Chain.BtcdCheckWitness
import BtcLean.Impl.ISA.X86.Chain.Model.ExistsBoxed

/-!
  # The assumptions about btcd's ValidateWitnessCommitment can hold on x86-64

  Checked claims:
  * `runs_checkWitness`: ValidateWitnessCommitment returns its verdict in a
    program that meets all assumptions at once, for each block of moderate size
    that starts with a coinbase.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Chain.Model (boxedInput)
open BtcLean.Impl.ISA.RV64.Go (Given NewCaches boxCells)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open Go Wide

/-- The cost of the witness check in the simple program. -/
theorem witnessCost_le {txs : List Tx} (few : txs.length ≤ 50)
    (size : (txs.map Tx.strippedSize).sum ≤ 0x100000) : witnessCost simple txs ≤ 0x4000000 := by
  have fee : simple.fee = 0x10000 := rfl
  have ids : idsCost simple txs =
      0x60000 * txs.length + 2 * (txs.map Tx.strippedSize).sum := by
    clear few size
    induction txs with
    | nil => rfl
    | cons tx txs ih =>
      simp only [idsCost, idCost, List.map_cons, List.sum_cons, List.length_cons, fee] at ih ⊢
      omega
  rw [witnessCost, calcCost, storeCost, moveRoom, ids, fee]
  omega

/-- ValidateWitnessCommitment returns in this program. So its theorem says something. -/
theorem runs_checkWitness (b : BtcLean.Block) {tx : Tx} {rest : List Tx}
    (txs : b.txs.val = tx :: rest) (base : tx.Coinbase) {start height : Nat}
    (active : start ≤ height) (few : b.txs.val.length ≤ 50) (size : b.size ≤ 0x100000)
    (small : (boxedInput 0 b []).length ≤ 0x100000) (f : Flags) (fs : Word) :
    ∃ (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (bs : List Word),
      BlockBoxAt G S (r 0) b ∧
      Leads G.p G.lib ⟨btcdAMD64CheckWitnessBase, r, f, m, fs⟩
        (Returned G ⟨btcdAMD64CheckWitnessBase, r, f, m, fs⟩
          ([(r 4 + 8#64, 8)] ++ boxCells bs) (witnessCost G b.txs.val) fun q heap =>
            Verdict (b.WitnessMalleationChecked start height) (q 0) ∧
              (b.WitnessMalleationChecked start height →
                ∃ new, NewCaches G.base m [] bs b.txs.val new heap)) := by
  have sum : (b.txs.val.map Tx.strippedSize).sum ≤ 0x100000 := by
    have := b.strippedSize_le_size
    rw [block_strippedSize] at this
    omega
  obtain ⟨S, r, bs, args, call⟩ := exists_boxed b 0 (by decide) [] (by omega) small
    (fun _ => 0x0f001000#64) (spill := 8) (depth := 520 + 312) (by decide) (by decide)
    ((witnessCost_le few sum).trans (by decide))
  have one : r 0 = 0x0f001000#64 := args 0 (by decide)
  have box := call.box
  have links := call.links
  rw [← one] at box links
  have code := call.contextCode
  exact ⟨simple, S, r, S.start, bs, box, leads_validateWitness call.contextLibs.witness
    ⟨code.witness, code.merkle, code.sizes⟩ call.ready call.args box links (by omega) call.caches
    txs base call.null active⟩

end BtcLean.Impl.ISA.X86.Chain.Model
