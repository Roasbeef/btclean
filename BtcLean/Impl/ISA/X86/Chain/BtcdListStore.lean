import BtcLean.Impl.ISA.X86.Chain.BtcdRootLoop
import BtcLean.Impl.ISA.X86.Chain.ListCode

/-!
  # The end of one pass in btcd's Block.Transactions on x86-64

  Checked claims:
  * `leads_listStore`: the pass stores the pointer to the new structure in the array and
    goes back to the head of the loop.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Activation)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {a c d e : Word} {i j k size : Nat}
  {n : List (Word × Nat)} {u r : Nat → Word} {start m : Memory} {f : Flags} {fs : Word}
  {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The end of one pass. The new structure is at `c`, and its place in the array is at
`e`. -/
theorem leads_listStore (rt : Runtime G) (room : ListRoom G u start a)
    (now : Now G.base S A (u 4 + 18446744073709551528#64) (G.deep + 24)
      ((c, 64) :: listCells u a e (j + 1)) ((c, 64) :: (listCells u a e (j + 1) ++ [(u 4, 8)]))
      n k m)
    (code : ListCode G m) (mid : Midway G 80 u start r m) (slots : ListSlots u a d size m)
    (array : Owned (reads G.p) (writes G.p) 8 (e, 8 * (j + 1)))
    (far : Away (e, 8 * (j + 1)) [(u 4 + 18446744073709551528#64, 88), (u 4 + 8#64, 8),
      (a + 72#64, 32), (u 4, 8)])
    (few : i < size) (small : size ≤ 2 ^ 20) (at1 : r 1 = a) (at2 : r 2 = c)
    (index : readLE m (u 4 + 18446744073709551568#64) 8 = BitVec.ofNat 64 i)
    (slot : d + BitVec.ofNat 64 i <<< 3 = e)
    (next : ∀ q g heap, Midway G 80 u start q heap → ListRegisters a d size (i + 1) q →
      q 2 = r 7 → ListSlots u a d size heap → ListCode G heap →
      Now G.base S A (u 4 + 18446744073709551528#64) (G.deep + 24)
        ((c, 64) :: listCells u a e (j + 1)) ((c, 64) :: (listCells u a e (j + 1) ++ [(u 4, 8)]))
        n k heap →
      readLE heap e 8 = c → Spares ((c, 64) :: (listCells u a e (j + 1) ++ [(u 4, 8)]))
        [(u 4 + 18446744073709551528#64, 8), (e, 8)] m heap →
      Leads G.p G.lib ⟨0x778fea#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x779102#64, r, f, m, fs⟩ post := by
  subst slot
  simp only [listCells, List.cons_append, List.nil_append] at now next ⊢
  list_open room mid slots code
  have flag := rt.flag
  xgo_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  xgo_run
  xgo_meet 0x77912d [1, 2, 6, 7, 8] with v heap
  xgo_run 234
  have store : Changes [(d + BitVec.ofNat 64 i <<< 3, 8)] heap
    (Btcd.RiscV.storeLE 8 heap (d + BitVec.ofNat 64 i <<< 3) c) := by region
  refine next _ _ _ (by xgo_midway) ⟨by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact⟩
    (by xtx_fact) ⟨by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact⟩
    ⟨by assumption, by assumption⟩ (now.stores (by region))
    (by simp only [readMemory, BitVec.ushiftRight_zero, BitVec.setWidth_eq])
    fun s mem x hit off => ?_
  refine (store x (outside_iff.mpr fun q one => outside_iff.mp off q (.tail _ one))).trans
    (spares s mem x hit (outside_iff.mpr fun q one => outside_iff.mp off q ?_))
  rw [List.mem_singleton.mp one]
  exact .head _

end BtcLean.Impl.ISA.X86.Chain
