import BtcLean.Impl.ISA.RV64.Chain.BtcdTxCoinbase
import BtcLean.Impl.ISA.X86.Chain.BtcdTxNulls

/-!
  # The test for a coinbase in btcd's transaction check on x86-64

  Checked claims:
  * `leads_txCoinbase`: the inlined IsCoinBaseTx finds out if the transaction
    has one input, which spends the null output.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given TxAt)
open BtcLean.Impl.ISA.RV64.Chain (null_parts coinbase_slots)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r r₀ : Nat → Word} {m m₀ : Memory} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The test for a coinbase transaction. The function goes on at `0x7c9407` for a
coinbase and otherwise at `0x7c93e8`. -/
theorem leads_txCoinbase {post : State → Prop} {a : Word} {e cost : Nat} (lib : BlockLibrary G)
    (gl : Globals G S) (ready : Ready G S r₀ m₀ [(r₀ 4 + 8#64, 8)] [] (G.deep + 592) cost)
    (slot : Owned (reads G.p) (writes G.p) 8 (r₀ 4 + 8#64, 8))
    (outer : Shown (reads G.p) 8 (r₀ 0, 8)) (outer' : Within S.I (r₀ 0, 8))
    (msg : readLE S.start (r₀ 0) 8 = a) {tx : Tx} (at_ : TxAt G.base S a tx)
    (some : slots tx ≠ []) (st : TxState G S r₀ m₀ cost a e r m) (at0 : r 0 = a)
    (yes : tx.Coinbase → ∀ q g heap, q 0 = a → TxState G S r₀ m₀ cost a e q heap →
      Leads G.p G.lib ⟨0x7c9407#64, q, g, heap, fs⟩ post)
    (no : ¬tx.Coinbase → ∀ q g heap, q 0 = a → TxState G S r₀ m₀ cost a e q heap →
      Leads G.p G.lib ⟨0x7c93e8#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c938b#64, r, f, m, fs⟩ post := by
  obtain ⟨now, code, mid, own, arg⟩ := st
  have shown : Shown (reads G.p) 8 _ := at_.shown
  have within := at_.own
  have len := at_.ins.len
  have lt := at_.ins.small
  have rows := at_.inputs
  simp only [BitVec.add_assoc, addLiterals] at len
  rw [coinbase_slots] at yes no
  generalize slots tx = xs at *
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil some
  obtain ⟨shown₁, inside, one, rest⟩ := rows
  have shown' : Shown (reads G.p) 8 _ := shown₁
  have vout := one.index
  have bytes : x.input.prevout.txid.bytes.length = 32 := x.input.prevout.txid.2
  have shownx : Shown (reads G.p) 8 _ := one.shown
  have ownx := one.own
  xgo_resume 584
  xgo_run
  have single : BitVec.ofNat 64 (x :: xs).length = 1#64 ↔ xs = [] := by
    rw [List.length_cons] at lt ⊢
    rw [← List.length_eq_zero_iff, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat]
    omega
  refine leads_branch (fun nil => ?_) fun more => ?_
  · obtain rfl := single.mp nil
    xgo_run
    have same : BitVec.setWidth 32 (BitVec.ofNat 64 x.input.prevout.vout.toNat) = 4294967295#32 ↔
        BitVec.ofNat 64 x.input.prevout.vout.toNat = 4294967295#64 := by
      have lt := x.input.prevout.vout.toNat_lt
      simp only [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    simp only [same]
    refine leads_branch (fun last => ?_) fun other => ?_
    · xgo_run
      xgo_call lib.texts x.input.prevout.txid.bytes (List.replicate 32 0) with q heap eq
      · rw [bytes]
      · exact one.hash
      · exact gl.zeroHash
      · rw [bytes, List.length_replicate]
      by_cases zero : x.input.prevout.txid.bytes = List.replicate 32 0
      · rw [ite_eq_left zero] at eq
        xgo_run
        rw [ite_eq_left (by rw [flip_byte, eq]; decide)]
        xgo_run 1607
        exact yes ⟨x, rfl, (null_parts _).mpr ⟨last, zero⟩⟩ _ _ _ (by xtx_fact) (by xtx_state)
      · rw [ite_eq_right zero] at eq
        xgo_run
        rw [ite_eq_right (by rw [flip_byte, eq]; decide)]
        xgo_run 1576
        refine no ?_ _ _ _ (by xtx_fact) (by xtx_state)
        rintro ⟨y, eq', null⟩
        cases eq'
        exact zero ((null_parts _).mp null).2
    · xgo_run 1576
      exact no (by simp [null_parts, other]) _ _ _ (by xtx_fact) (by xtx_state)
  · xgo_run 1576
    exact no (by simp [single.not.mp more]) _ _ _ (by xtx_fact) (by xtx_state)

end BtcLean.Impl.ISA.X86.Chain
