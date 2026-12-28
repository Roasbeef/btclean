import BtcLean.Impl.ISA.RV64.Chain.BtcdCoinbaseHeight

/-!
  # btcd's CheckSerializedHeight on RV64

  The function reads the height from the script of the coinbase and compares it with the
  height of the block.

  Checked claims:
  * `leads_serializedHeight`: the result is nil exactly if the script starts with the push of
    the height. This is the test that Bitcoin Core makes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.BlockRules
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {tx : Tx}

/-- The function compares the numbers. -/
private theorem same_word {v : Int} {h : Nat} {w : Word} (low : -2 ^ 31 ≤ v) (up : v < 2 ^ 31)
    (high : h < 2 ^ 31) (value : w.setWidth 32 = BitVec.ofInt 32 v) :
    (w.setWidth 32).signExtend 64 = ((BitVec.ofNat 64 h).setWidth 32).signExtend 64 ↔ v = h := by
  have word : (BitVec.ofNat 64 h).setWidth 32 = BitVec.ofInt 32 h := by
    rw [BitVec.setWidth_ofNat_of_le (by decide), BitVec.ofInt_natCast]
  have sign {v : Int} (low : -2 ^ 31 ≤ v) (up : v < 2 ^ 31) :
      ((BitVec.ofInt 32 v).signExtend 64).toInt = v := by
    have small : v.bmod (2 ^ 32) = v := by rw [Int.bmod_eq_of_le] <;> omega
    rw [BitVec.signExtend, BitVec.toInt_ofInt, BitVec.toInt_ofInt, small, Int.bmod_eq_of_le] <;>
      omega
  rw [value, word, ← BitVec.toInt_inj, sign low up, sign (by omega) (by omega)]

set_option maxRecDepth 65536 in
/-- CheckSerializedHeight gets the coinbase transaction and the height of the block. -/
theorem leads_serializedHeight (libs : HeightLibs G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdBlockContextRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 16)] [] (G.deep + 584 + 104) (11 * G.fee + 34))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16)) (at_ : BoxAt G S (r 10) tx)
    {first : TxIn} {more : List TxIn} (some : tx.body.inputs.val = first :: more) {h : Nat}
    (high : h < 2 ^ 31) (at11 : r 11 = BitVec.ofNat 64 h) :
    Leads G.p G.lib ⟨btcdRV64SerializedHeightBase, r, m⟩
      (Returned G ⟨btcdRV64SerializedHeightBase, r, m⟩ [(r 2 + 8#64, 16)] (11 * G.fee + 34)
        fun q _ => Verdict (coinbaseHeightPrefix h <+: first.scriptSig.code.val) (q 10)) := by
  have type : Within S.I (0x52c600#64, 48) := libs.gl.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := libs.gl.ruleError.read 0 8 24 (by decide)
  have rt := libs.rt
  go_start 104
  go_run
  go_call leads_coinbaseHeight (tx := tx) libs jumps code _ _ some with u heap result
  rcases result with ⟨nil, v, low, up, value, pre⟩ | ⟨table, none⟩
  · have same := same_word low up high value
    go_run
    refine leads_branch (fun yes => ?_) fun no => ?_
    · replace yes := same.mp yes
      subst yes
      go_run
      go_return
      exact .yes pre rfl
    · replace no := same.not.mp no
      go_run
      go_call rt.convT32 _ _ _ with v heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
      go_run
      go_call rt.convT32 _ _ _ with w heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
      go_run
      go_call rt.sprintf _ _ _ [(v 10, 4), (w 10, 4)] 2 with q heap ⟨text, fresh, string⟩
      · go_prints
      · intro i lt
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        all_goals simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero,
          Nat.mul_one, Nat.reduceAdd]
        · exact .number _ 4 (by decide) (by region) (by region)
        · exact .number _ 4 (by decide) (by region) (by region)
      go_run
      go_call rt.convT _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
      go_run
      go_return
      exact .no (fun want => no (push_unique low up (by omega) (by omega) pre want)) rfl
  · go_run
    go_return
    exact .no (none h high) rfl

end BtcLean.Impl.ISA.RV64.Chain
