import BtcLean.Impl.ISA.BlockImages.BtcdMerkleRV64
import BtcLean.Impl.ISA.RV64.Chain.TxState

/-!
  # The size of btcd's merkle store on RV64

  The function CalcMerkleRoot makes room for as many roots as the number of
  transactions has binary digits. The code takes the digits of the last byte from a
  table. The store can grow, so the proof needs only that the room is small.

  Checked claims:
  * `leads_rootSize`: the room is for at most 311 roots.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The program can read the table `math/bits.len8tab`. -/
abbrev LenTable (G : Program) : Prop := Shown G.p.readable 1 (0x5d95e6#64, 256)

set_option maxRecDepth 65536 in
/-- The code before the allocation of the roots. -/
theorem leads_rootSize {G : Program} {m : Memory} {r : Nat → Word} {post : State → Prop}
    (table : LenTable G) (code : Linked G.p BtcdMerkleRV64.image m) (some : r 11 ≠ 0#64)
    (next : ∀ q cap, q 2 = r 2 → q 27 = r 27 → q 5 = BitVec.ofNat 64 cap → cap ≤ 311 →
      Leads G.p G.lib ⟨0x2ece54#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2ece02#64, r, m⟩ post := by
  have last (q : Nat → Word) (t : Nat) (top : q 2 = r 2) (thread : q 27 = r 27)
      (low : q 6 = BitVec.ofNat 64 t) (le : t ≤ 56) :
      Leads G.p G.lib ⟨0x2ece3a#64, q, m⟩ post := by
    have small : (q 5 &&& 255#64).toNat < 256 := by
      rw [BitVec.toNat_and]
      exact Nat.and_lt_two_pow (n := 8) _ (by decide)
    have shown : Shown G.p.readable 1 ((q 5 &&& 255#64) + 0x5d95e6#64, 1) := by
      have := table.2.field (q 5 &&& 255#64).toNat 1 (by omega)
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm] at this
      exact ⟨Nat.mod_one _, this⟩
    go_run 188
    have byte : (readLE m ((q 5 &&& 255#64) + 0x5d95e6#64) 1).toNat < 256 := by
      rw [Btcd.RiscV.readByte, BitVec.toNat_setWidth]
      exact (Nat.mod_le _ _).trans_lt (BitVec.isLt _)
    refine next _ ((readLE m ((q 5 &&& 255#64) + 0x5d95e6#64) 1).toNat + t)
      (by tx_fact) (by tx_fact) ?_ (by omega)
    simp only [↓readPut, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have mid (q : Nat → Word) (t : Nat) (top : q 2 = r 2) (thread : q 27 = r 27)
      (low : q 6 = BitVec.ofNat 64 t) (le : t ≤ 48) :
      Leads G.p G.lib ⟨0x2ece2c#64, q, m⟩ post := by
    go_run
    refine leads_branch (fun _ => ?_) fun _ => ?_
    · exact last _ t (by tx_fact) (by tx_fact) (by tx_fact) (by omega)
    · go_run 162
      exact last _ (t + 8) (by tx_fact) (by tx_fact) (by tx_fact) (by omega)
  have first (q : Nat → Word) (t : Nat) (top : q 2 = r 2) (thread : q 27 = r 27)
      (low : q 6 = BitVec.ofNat 64 t) (le : t ≤ 32) :
      Leads G.p G.lib ⟨0x2ece20#64, q, m⟩ post := by
    go_run
    refine leads_branch (fun _ => ?_) fun _ => ?_
    · exact mid _ t (by tx_fact) (by tx_fact) (by tx_fact) (by omega)
    · go_run 148
      exact mid _ (t + 16) (by tx_fact) (by tx_fact) (by tx_fact) (by omega)
  go_run
  rw [ite_eq_right some]
  go_run
  refine leads_branch (fun _ => ?_) fun _ => ?_
  · go_run 136
    exact first _ 0 (by tx_fact) (by tx_fact) (by tx_fact) (by omega)
  · go_run 136
    exact first _ 32 (by tx_fact) (by tx_fact) (by tx_fact) (by omega)

end BtcLean.Impl.ISA.RV64.Chain
