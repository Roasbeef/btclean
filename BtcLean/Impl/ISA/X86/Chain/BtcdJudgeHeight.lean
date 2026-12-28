import BtcLean.Impl.ISA.X86.Chain.BtcdCompareScript

/-!
  # The end of btcd's ExtractCoinbaseHeight on x86-64

  The function reads the four bytes of a number at once and passes the number to compareScript.

  Checked claims:
  * `leads_judgeHeight`: the function returns this number if the script starts with its push.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Text)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}
  {script : List UInt8}

set_option maxRecDepth 65536 in
/-- The function has read four bytes of the height and calls compareScript. -/
theorem leads_judgeHeight {q : Nat → Word} {g : Flags} {heap : Memory} (libs : HeightLibs G S)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 480 + 128) (7 * G.fee + 34))
    (code : Linked G.p BtcdBlockContextAMD64.image heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 8)], 7 * G.fee + 34, m⟩
      (r 4 + 18446744073709551488#64) (G.deep + 480)
      [(r 4 + 18446744073709551488#64, 128), (r 4 + 8#64, 8)]
      [(r 4 + 18446744073709551488#64, 128), (r 4 + 8#64, 8), (r 4, 8)] [] (7 * G.fee + 34) heap)
    (mid : Midway G 120 r m q heap) {p : Word} (at3 : q 3 = p)
    (at1 : q 1 = BitVec.ofNat 64 script.length) (small : script.length < 2 ^ 63)
    (text : Text G.base S p script) {w : Nat} (lt : w < 2 ^ 32)
    (word : readLE heap (r 4 + 18446744073709551536#64) 4 = BitVec.ofNat 64 w) :
    Leads G.p G.lib ⟨0x7ca8fe#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64CoinbaseHeightBase, r, f, m, fs⟩
        [(r 4 + 8#64, 8)] (7 * G.fee + 34) fun q _ =>
          (q 3 = 0#64 ∧ q 0 = BitVec.ofNat 64 w ∧
            pushInt64 (BitVec.ofNat 32 w).toInt <+: script) ∨
          (q 3 = ruleErrorTable ∧ ¬pushInt64 (BitVec.ofNat 32 w).toInt <+: script)) := by
  xgo_resume 120
  have low := BitVec.le_toInt (BitVec.ofNat 32 w)
  have high := BitVec.toInt_lt (x := BitVec.ofNat 32 w)
  have height : (BitVec.ofNat 64 w).setWidth 32 =
      BitVec.ofInt 32 (BitVec.ofNat 32 w).toInt := by
    rw [BitVec.ofInt_toInt]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  xgo_run
  xgo_call leads_compareScript (v := (BitVec.ofNat 32 w).toInt) (script := script) libs code _
    _ low high with u heap verdict
  · rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
    exact height
  by_cases good : pushInt64 (BitVec.ofNat 32 w).toInt <+: script
  · have nil := verdict.1 good
    xgo_run
    xgo_return
    refine .inl ⟨by xtx_fact, ?_, good⟩
    rw [BitVec.setWidth_ofNat_of_le (by decide), BitVec.setWidth_ofNat_of_le_of_lt (by decide)
      (by omega)]
  · have bad := verdict.2 good
    xgo_run
    xgo_return
    exact .inr ⟨by xtx_fact, good⟩

end BtcLean.Impl.ISA.X86.Chain
