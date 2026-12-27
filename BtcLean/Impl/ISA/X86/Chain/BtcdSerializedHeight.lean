import BtcLean.Impl.ISA.X86.Chain.BtcdCoinbaseHeight

/-!
  # btcd's CheckSerializedHeight on x86-64

  The function reads the height from the script of the coinbase and compares it with the
  height of the block.

  Checked claims:
  * `leads_serializedHeight`: the result is nil exactly if the script starts with the push of
    the height. This is the test that Bitcoin Core makes.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given BoxAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word} {tx : Tx}

/-- The function compares the numbers. -/
private theorem same_word {v : Int} {h : Nat} {w : Word} (low : -2 ^ 31 ≤ v) (up : v < 2 ^ 31)
    (high : h < 2 ^ 31) (value : w.setWidth 32 = BitVec.ofInt 32 v) :
    w.setWidth 32 = (BitVec.ofNat 64 h).setWidth 32 ↔ v = h := by
  rw [value, BitVec.setWidth_ofNat_of_le (by decide), ← BitVec.toNat_inj, BitVec.toNat_ofInt,
    BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- CheckSerializedHeight gets the coinbase transaction and the height of the block. -/
theorem leads_serializedHeight (libs : HeightLibs G S)
    (code : Linked G.p BtcdBlockContextAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 16)] [] (G.deep + 608 + 112) (11 * G.fee + 34))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16)) (at_ : BoxAt G.base S (r 0) tx)
    {first : TxIn} {more : List TxIn} (some : tx.body.inputs.val = first :: more) {h : Nat}
    (high : h < 2 ^ 31) (at3 : r 3 = BitVec.ofNat 64 h) :
    Leads G.p G.lib ⟨btcdAMD64SerializedHeightBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64SerializedHeightBase, r, f, m, fs⟩ [(r 4 + 8#64, 16)]
        (11 * G.fee + 34) fun q _ =>
          Verdict (coinbaseHeightPrefix h <+: first.scriptSig.code.val) (q 0)) := by
  have type : Within S.I (0xa42ba0#64, 48) := libs.gl.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := libs.gl.ruleError.read 0 8 24 (by decide)
  have rt := libs.rt
  xgo_start 104
  xgo_run
  xgo_call leads_coinbaseHeight (tx := tx) libs code _ _ some with u heap result
  rcases result with ⟨nil, v, low, up, value, pre⟩ | ⟨table, none⟩
  · have same := same_word low up high value
    xgo_run
    by_cases yes : BitVec.setWidth 32 (u 0) = BitVec.setWidth 32 (BitVec.ofNat 64 h)
    · rw [ite_eq_left yes]
      replace yes := same.mp yes
      subst yes
      xgo_run
      xgo_return
      exact .yes pre (by xtx_fact)
    · rw [ite_eq_right yes]
      replace yes := same.not.mp yes
      xgo_run
      xgo_call rt.convT32 with v heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
      xgo_run
      xgo_call rt.convT32 with w heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
      xgo_run
      xgo_call rt.sprintf _ _ _ _ _ [(v 0, 4), (w 0, 4)] 2 with q heap ⟨text, fresh, string⟩
      · xgo_prints
      · intro i lt
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        all_goals simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero,
          Nat.mul_one, Nat.reduceAdd, BitVec.add_assoc]
        · exact .number _ 4 (by decide) (by region) (by region)
        · exact .number _ 4 (by decide) (by region) (by region)
      xgo_run
      xgo_call rt.convT _ _ _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
      xgo_run
      xgo_return
      exact .no (fun want => yes (push_unique low up (by omega) (by omega) pre want)) (by xtx_fact)
  · xgo_run
    xgo_return
    exact .no (none h high) (by xtx_fact)

end BtcLean.Impl.ISA.X86.Chain
