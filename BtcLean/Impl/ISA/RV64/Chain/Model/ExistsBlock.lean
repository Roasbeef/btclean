import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockWeight
import BtcLean.Impl.ISA.RV64.Chain.Model.Images
import BtcLean.Impl.ISA.RV64.Chain.Model.Layout
import BtcLean.Impl.ISA.RV64.Chain.Model.Library

/-!
  # The assumptions about btcd can hold for any block

  This module puts a block at the address of the inputs. The caller has
  prepared a call and passes a btcutil.Block that points to it.

  Checked claims:
  * `exists_block`: there are a program and a memory with this block that meet
    all assumptions at once.
  * `runs_blockWeight`: GetBlockWeight returns in this program.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- A btcutil.Block at `a` that points to the block behind it. -/
def boxBytes (a : Nat) (b : BtcLean.Block) : List (BitVec 8) := le 8 (a + 8) ++ blockBytes (a + 8) b

/-- The bytes of the input are in the first memory. -/
theorem Holds.input_bytes {l : List (BitVec 8)} (small : l.length ≤ 0x100000) :
    Holds (given (parts l.toArray)) 0x0f001000 l := by
  have held := input_constant (bytes := l.toArray) (by simpa using small)
  refine ⟨by omega, fun j lt => ⟨?_, ?_⟩⟩
  · rw [BitVec.ofNat_add]
    exact held.own _ (hits_offset (by simpa using lt))
  · rw [BitVec.ofNat_add]
    have := held.mapped j (by simpa using lt)
    simpa [lt] using this

/-- One program and one memory meet the assumptions of a function that gets a
block. The layout of the block has at most one megabyte. -/
theorem exists_block (b : BtcLean.Block) (small : (boxBytes 0x0f001000 b).length ≤ 0x100000)
    {depth calls : Nat} (deep : depth ≤ 0x100000) (cheap : calls ≤ 0x400) :
    ∃ (G : Program) (S : Given) (r : Nat → Word) (m : Memory),
      Runtime G ∧ Linked G.p BtcdJumpsRV64.image m ∧ Linked G.p BtcdSizesRV64.image m ∧
      Ready G S r m [] [] (G.deep + depth) (calls * G.fee) ∧
      Shown G.p.readable 8 (r 10, 8) ∧ Within S.I (r 10, 8) ∧
      BlockAt G S (S.data (r 10)) b := by
  have small' : (boxBytes 0x0f001000 b).toArray.size ≤ 0x100000 := by simpa using small
  have held := Holds.input_bytes small
  have first := held.left.number (by decide) (by decide)
  refine ⟨simple, given (parts (boxBytes 0x0f001000 b).toArray),
    fun k => if k = 2 then 0x28000000#64 else if k = 27 then 0x0f000000#64 else
      if k = 10 then input else 0#64, Model.first (parts (boxBytes 0x0f001000 b).toArray),
    simple_runtime, jumps_linked small', sizes_linked small',
    start_ready (images_fit small') guard_mem (show (0 : Word).toNat % 2 = 0 by decide) rfl
      ⟨?_, show 0x28000000 ≤ 0x30000000 by decide, show 0x28000000 % 8 = 0 by decide⟩
      (by simp) (by simp) ?_,
    held.left.shown (by decide) (by simp), held.left.within (by simp), ?_⟩
  · change 0x20000000 + (0x1000 + depth) ≤ 0x28000000
    omega
  · change calls * 0x10000 ≤ _
    omega
  · have block := held.right
    rw [le_length] at block
    change BlockAt _ _ (Btcd.RiscV.readLE _ (BitVec.ofNat 64 0x0f001000) 8) b
    rw [first]
    exact block.block b (by decide)

/-- GetBlockWeight returns in this program, for each such block. So its
theorem says something. -/
theorem runs_blockWeight (b : BtcLean.Block)
    (small : (boxBytes 0x0f001000 b).length ≤ 0x100000) :
    ∃ (G : Program) (r : Nat → Word) (m : Memory),
      Leads G.p G.lib ⟨btcdRV64BlockWeightBase, r, m⟩
        (Returned G ⟨btcdRV64BlockWeightBase, r, m⟩ [] 0 fun q _ =>
          q 10 = BitVec.ofNat 64 b.weight) := by
  obtain ⟨G, S, r, m, _, _, code, ready, shown, own, at_⟩ :=
    exists_block b small (depth := 96) (calls := 0) (by decide) (by decide)
  rw [Nat.zero_mul] at ready
  exact ⟨G, r, m, leads_blockWeight code ready shown own at_⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
