import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdMerkleRV64
import BtcLean.Impl.ISA.BlockImages.BtcdSizesRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # The end of one pass in btcd's Block.Transactions on RV64

  Checked claims:
  * `leads_listStore`: the pass stores the pointer to the new structure in the array and
    goes back to the head of the loop.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {a c d e sp : Word} {i j k size : Nat}
  {n : List (Word × Nat)} {r : Nat → Word} {m : Memory}
  {post : Btcd.RiscV.State → Prop}

set_option maxRecDepth 65536 in
/-- The end of one pass. The new structure is at `c`, and its place in the array is at
`e`. -/
theorem leads_listStore (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdMerkleRV64.image m) (sizes : Linked G.p BtcdSizesRV64.image m)
    (now : Now G S A sp (G.deep + 16)
      [(c, 64), (sp, 88), (sp + 96#64, 8), (a + 72#64, 32), (e, 8 * (j + 1))]
      [(c, 64), (sp, 88), (sp + 96#64, 8), (a + 72#64, 32), (e, 8 * (j + 1))] n k m)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 88))
    (cells : Owned G.p.readable G.p.writable 8 (a + 72#64, 32))
    (array : Owned G.p.readable G.p.writable 8 (e, 8 * (j + 1)))
    (far : Away (e, 8 * (j + 1)) [(sp, 88), (sp + 96#64, 8), (a + 72#64, 32)])
    (few : i < size) (small : size ≤ 2 ^ 20)
    (top : r 2 = sp) (thread : r 27 = G.thread) (at5 : r 5 = a) (at13 : r 13 = c)
    (index : readLE m (sp + 40#64) 8 = BitVec.ofNat 64 i)
    (offset : readLE m (sp + 48#64) 8 = BitVec.ofNat 64 i <<< 3)
    (place : readLE m (sp + 80#64) 8 = e)
    (num : readLE m (sp + 56#64) 8 = BitVec.ofNat 64 size)
    (ptr : readLE m (a + 72#64) 8 = d) (len : readLE m (a + 80#64) 8 = BitVec.ofNat 64 size)
    (slot : d + BitVec.ofNat 64 i <<< 3 = e)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → q 10 = a → q 6 = e + 8#64 →
      q 7 = BitVec.ofNat 64 size → q 8 = BitVec.ofNat 64 (i + 1) → q 5 = r 8 →
      Now G S A sp (G.deep + 16)
        [(c, 64), (sp, 88), (sp + 96#64, 8), (a + 72#64, 32), (e, 8 * (j + 1))]
        [(c, 64), (sp, 88), (sp + 96#64, 8), (a + 72#64, 32), (e, 8 * (j + 1))] n k heap →
      readLE heap e 8 = c → Spares
        [(c, 64), (sp, 88), (sp + 96#64, 8), (a + 72#64, 32), (e, 8 * (j + 1))] [(e, 8)] m heap →
      Linked G.p BtcdJumpsRV64.image heap → Linked G.p BtcdMerkleRV64.image heap →
      Linked G.p BtcdSizesRV64.image heap →
      Leads G.p G.lib ⟨0x2b7738#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2b781a#64, r, m⟩ post := by
  have flag := rt.flag
  have skirts := now.skirts
  have still := now.world.still
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run
  rw [slot]
  go_meet 0x2b7848 [5, 6 ↦ e, 7, 8, 13] with v heap
  go_run 216
  have store : Changes [(e, 8)] heap (Btcd.RiscV.storeLE 8 heap e c) := by region
  exact next _ _ (by go_word) (by go_word) (by go_word) (by go_word) (by go_word)
    (by go_word) (by go_word) (now.stores (by region)) (by simp only [readMemory])
    (fun s mem x hit off => (store x off).trans (spares s mem x hit (List.forall_mem_nil _)))
    jumps code sizes

end BtcLean.Impl.ISA.RV64.Chain
