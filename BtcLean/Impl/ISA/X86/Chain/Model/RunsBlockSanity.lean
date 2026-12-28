import BtcLean.Impl.ISA.RV64.Chain.Model.RunsBlockSanity
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockSanity
import BtcLean.Impl.ISA.X86.Chain.Model.ExistsBoxed

/-!
  # The assumptions about btcd's checkBlockSanity can hold on x86-64

  Checked claims:
  * `runs_blockSanity`: checkBlockSanity returns its verdict in a program that
    meets all assumptions at once, for each block of moderate size, each limit
    below 2^256, each time and all flags.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Chain.Model (boxedInput scriptCount)
open BtcLean.Impl.ISA.RV64.Go (Given boxCells)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open Go Wide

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
    (small : (boxedInput limit b []).length ≤ 0x100000) (f : Flags) (fs : Word) :
    ∃ (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (bs : List Word),
      BlockBoxAt G S (r 0) b ∧ r 6 = flags ∧
      Leads G.p G.lib ⟨btcdAMD64BlockSanityBase, r, f, m, fs⟩
        (Returned G ⟨btcdAMD64BlockSanityBase, r, f, m, fs⟩
          ([(r 4 + 8#64, 40)] ++ boxCells bs) (sanityCost G sets b.txs.val)
          (BlockVerdict G m [] bs b limit (r 6 &&& 2#64 == 0#64) (· = now))) := by
  have sum : (b.txs.val.map Tx.strippedSize).sum ≤ 0x100000 := by
    have := b.strippedSize_le_size
    rw [block_strippedSize] at this
    omega
  obtain ⟨S, r, bs, args, call⟩ := exists_boxed b limit less [] (by omega) small
    (fun k => if k = 0 then 0x0f001000#64 else if k = 3 then 0x0f001068#64 else
      if k = 1 then 0xb0ec60#64 else if k = 7 then BitVec.ofNat 64 now else flags)
    (spill := 40) (depth := 592 + 584) (by decide) (by decide)
    ((sanityCost_le few scripts sum).trans (by decide))
  have one : r 0 = 0x0f001000#64 := args 0 (by decide)
  have two : r 3 = 0x0f001068#64 := args 3 (by decide)
  have three : r 1 = 0xb0ec60#64 := args 1 (by decide)
  have four : r 7 = BitVec.ofNat 64 now := args 7 (by decide)
  have five : r 6 = flags := args 6 (by decide)
  have libs := call.libs (r 7)
  have clock : (r 7).toNat % 2 ^ 40 = now := by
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

end BtcLean.Impl.ISA.X86.Chain.Model
