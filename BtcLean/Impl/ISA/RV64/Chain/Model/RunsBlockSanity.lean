import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockSanity
import BtcLean.Impl.ISA.RV64.Chain.Model.ExistsBoxed

/-!
  # The assumptions about btcd's checkBlockSanity can hold

  Checked claims:
  * `runs_blockSanity`: checkBlockSanity returns its verdict in a program that
    meets all assumptions at once, for each block of moderate size, each limit
    below 2^256, each time and all flags.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open Go Wide

/-- The number of scripts of these transactions. -/
def scriptCount (txs : List Tx) : Nat :=
  (txs.map fun tx => tx.body.inputs.val.length + tx.body.outputs.val.length).sum

/-- The cost of the block check in the simple program. -/
theorem sanityCost_le {txs : List Tx} (few : txs.length ≤ 50) (scripts : scriptCount txs ≤ 300)
    (size : (txs.map Tx.strippedSize).sum ≤ 0x100000) :
    sanityCost simple sets txs ≤ 0x7800000 := by
  have fee : simple.fee = 0x10000 := rfl
  have costs : eachCost simple sets txs ≤ 0x40000 * txs.length + 56 * scriptCount txs ∧
      hashCost simple txs = 0x40000 * txs.length + 2 * (txs.map Tx.strippedSize).sum ∧
      countsCost simple txs = 0x20000 * scriptCount txs ∧
      idsCost simple txs = 0x60000 * txs.length + 2 * (txs.map Tx.strippedSize).sum := by
    clear few scripts size
    induction txs with
    | nil => exact ⟨le_rfl, rfl, rfl, rfl⟩
    | cons tx txs ih =>
      have ins : (slots tx).length = tx.body.inputs.val.length := by
        rw [← slots_inputs, List.length_map]
      have total : sets.total tx.body.inputs.val.length = 56 * tx.body.inputs.val.length := rfl
      simp only [eachCost, hashCost, countsCost, idsCost, scriptCount, List.map_cons,
        List.sum_cons, List.length_cons, idCost, countCost, total, ins, fee] at ih ⊢
      omega
  have total : sets.total txs.length = 56 * txs.length := rfl
  obtain ⟨each, hash, count, ids⟩ := costs
  rw [sanityCost, bodyCost, calcCost, storeCost, moveRoom, hash, count, ids, total, fee]
  omega

/-- checkBlockSanity returns in this program. So its theorem says something. -/
theorem runs_blockSanity (b : BtcLean.Block) (limit : Nat) (less : limit < 2 ^ 256) (flags : Word)
    (now : Nat) (soon : now < 2 ^ 40) (few : b.txs.val.length ≤ 50)
    (scripts : scriptCount b.txs.val ≤ 300) (size : b.size ≤ 0x100000)
    (small : (boxedInput limit b []).length ≤ 0x100000) :
    ∃ (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (bs : List Word),
      BlockBoxAt G S (r 10) b ∧ r 14 = flags ∧
      Leads G.p G.lib ⟨btcdRV64BlockSanityBase, r, m⟩ (Returned G ⟨btcdRV64BlockSanityBase, r, m⟩
        ([(r 2 + 8#64, 40)] ++ boxCells bs) (sanityCost G sets b.txs.val)
        (BlockVerdict G m [] bs b limit (r 14 &&& 2#64 == 0#64) (· = now))) := by
  have sum : (b.txs.val.map Tx.strippedSize).sum ≤ 0x100000 := by
    have := b.strippedSize_le_size
    rw [block_strippedSize] at this
    omega
  obtain ⟨S, r, bs, args, call⟩ := exists_boxed b limit less [] (by omega) small
    (fun k => if k = 10 then 0x0f001000#64 else if k = 11 then 0x0f001068#64 else
      if k = 12 then 0x5d9970#64 else if k = 13 then BitVec.ofNat 64 now else flags)
    (spill := 40) (depth := 584 + 576) (by decide) (by decide)
    ((sanityCost_le few scripts sum).trans (by decide))
  have one : r 10 = 0x0f001000#64 := args 10 (by decide) (by decide) (by decide)
  have two : r 11 = 0x0f001068#64 := args 11 (by decide) (by decide) (by decide)
  have three : r 12 = 0x5d9970#64 := args 12 (by decide) (by decide) (by decide)
  have four : r 13 = BitVec.ofNat 64 now := args 13 (by decide) (by decide) (by decide)
  have five : r 14 = flags := args 14 (by decide) (by decide) (by decide)
  have libs := call.libs (r 13)
  have clock : (r 13).toNat % 2 ^ 40 = now := by
    rw [four, BitVec.toNat_ofNat]
    omega
  rw [clock] at libs
  obtain ⟨d, len, cap, max⟩ := call.max
  have box := call.box
  have links := call.links
  rw [← one] at box links
  rw [← two] at max
  exact ⟨simple, S, r, S.start, bs, box, five, leads_blockSanity libs call.code call.ready call.args
    box links max three rfl (by omega) call.caches⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
