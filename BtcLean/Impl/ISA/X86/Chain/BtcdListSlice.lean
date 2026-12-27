import BtcLean.Impl.ISA.X86.Chain.BtcdListStore
import BtcLean.Impl.ISA.X86.Chain.Go.SliceMask

/-!
  # The stored bytes of a transaction in btcd's Block.Transactions on x86-64

  The bytes of a block have the bytes of its transactions one after the other.

  Checked claims:
  * `leads_listSlice`: the new structure gets the slice of the next `size` bytes. Then the pass
    stores its pointer.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Activation)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {a c d e : Word}
  {i j k n size o total : Nat} {ns : List (Word × Nat)} {u r : Nat → Word} {start m : Memory}
  {f : Flags} {fs : Word} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The pass cuts `size` bytes at the offset `o` from the stored bytes of the block, whose
capacity is `total`. -/
theorem leads_listSlice (rt : Runtime G) (room : ListRoom G u start a)
    (now : Now G.base S A (u 4 + 18446744073709551528#64) (G.deep + 24)
      ((c, 64) :: listCells u a e (j + 1)) ((c, 64) :: (listCells u a e (j + 1) ++ [(u 4, 8)]))
      ns k m)
    (code : ListCode G m) (mid : Midway G 80 u start r m) (slots : ListSlots u a d n m)
    (shown : Shown (reads G.p) 8 (a, 104)) (own : Within S.I (a, 32))
    (box : Owned (reads G.p) (writes G.p) 8 (c, 64))
    (clear : Away (c, 64) (listCells u a e (j + 1) ++ [(u 4, 8)]))
    (array : Owned (reads G.p) (writes G.p) 8 (e, 8 * (j + 1)))
    (far : Away (e, 8 * (j + 1)) [(u 4 + 18446744073709551528#64, 88), (u 4 + 8#64, 8),
      (a + 72#64, 32), (u 4, 8)])
    (few : i < n) (small : n ≤ 2 ^ 20) (at0 : r 0 = BitVec.ofNat 64 size) (at1 : r 1 = a)
    (index : readLE m (u 4 + 18446744073709551568#64) 8 = BitVec.ofNat 64 i)
    (place : readLE m (u 4 + 18446744073709551560#64) 8 = BitVec.ofNat 64 o)
    (new : readLE m (u 4 + 18446744073709551584#64) 8 = c)
    (space : readLE S.start (a + 24#64) 8 = BitVec.ofNat 64 total)
    (fit : o + size ≤ total) (pos : 0 < size) (little : total < 2 ^ 63)
    (slot : d + BitVec.ofNat 64 i <<< 3 = e)
    (next : ∀ q g heap, Midway G 80 u start q heap → ListRegisters a d n (i + 1) q →
      q 2 = BitVec.ofNat 64 (o + size) → ListSlots u a d n heap → ListCode G heap →
      Now G.base S A (u 4 + 18446744073709551528#64) (G.deep + 24)
        ((c, 64) :: listCells u a e (j + 1)) ((c, 64) :: (listCells u a e (j + 1) ++ [(u 4, 8)]))
        ns k heap →
      readLE heap (c + 40#64) 8 = BitVec.ofNat 64 o + readLE S.start (a + 8#64) 8 →
      readLE heap (c + 48#64) 8 = BitVec.ofNat 64 size →
      readLE heap (c + 56#64) 8 = BitVec.ofNat 64 (total - o) →
      readLE heap e 8 = c → Spares ((c, 64) :: (listCells u a e (j + 1) ++ [(u 4, 8)]))
        [(u 4 + 18446744073709551528#64, 8), (e, 8), (c + 40#64, 24)] m heap →
      Leads G.p G.lib ⟨0x778fea#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x779091#64, r, f, m, fs⟩ post := by
  subst slot
  simp only [listCells, List.cons_append, List.nil_append] at now next clear ⊢
  list_open room mid slots code
  have flag := rt.flag
  xgo_run
  rw [← BitVec.ofNat_add, ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  xgo_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  xgo_run 455
  rw [gap_ge (by omega), kept_mask (by omega) (by omega)]
  xgo_run 480
  xgo_meet 0x7790f2 [1, 2, 6, 7] with w heap
  xgo_run 514
  generalize BitVec.ofNat 64 o + readLE S.start (a + 8#64) 8 = z at *
  have stored := now.stores (m' := storeLE 8 heap (c + 40#64) z) (by region)
  refine leads_listStore (c := c) rt room stored ⟨merkle, sizes⟩ (by xgo_midway)
    ⟨by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact⟩ array far
    (i := i) (by omega) small (by xtx_fact) (by xtx_fact) (by xtx_fact) rfl ?_
  intro y g after mid regs at2 slots code now slot spares'
  simp only [listCells, List.cons_append, List.nil_append] at now spares'
  refine next y g after mid regs (at2.trans (by xtx_fact)) slots code now
    (by simp only [readMemory]) (by simp only [readMemory]) (by simp only [readMemory]) slot
    fun s mem x hit off => ?_
  have three : Outside [(c + 40#64, 24)] x := outside_iff.mpr fun q one =>
    outside_iff.mp off q (.tail _ (.tail _ one))
  have two : Outside [(u 4 + 18446744073709551528#64, 8), (d + BitVec.ofNat 64 i <<< 3, 8)] x :=
    outside_iff.mpr fun q one => outside_iff.mp off q (List.mem_append_left [_] one)
  have one : Outside [(u 4 + 18446744073709551528#64, 8)] x := outside_iff.mpr fun q one =>
    outside_iff.mp off q (List.mem_append_left [_, _] one)
  exact (spares' s mem x hit two).trans
    (((show Changes [(c + 40#64, 24)] _ _ by region) x three).trans
      ((spares s mem x hit one).trans ((show Changes [(c + 40#64, 24)] _ _ by region) x three)))

end BtcLean.Impl.ISA.X86.Chain
