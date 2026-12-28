import BtcLean.Impl.ISA.RV64.Chain.BtcdCompareScript

/-!
  # The end of btcd's ExtractCoinbaseHeight on RV64

  The function joins four bytes to a number and passes the number to compareScript.

  Checked claims:
  * `leads_judgeHeight`: the function returns this number if the script starts with its push.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {script : List UInt8}

private theorem join_word {a b i : Nat} (low : b < 2 ^ i) (small : a * 2 ^ i + b < 2 ^ 64) :
    BitVec.ofNat 64 a <<< i ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a * 2 ^ i + b) := by
  have pos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have le : a ≤ a * 2 ^ i := Nat.le_mul_of_pos_right a pos
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt (a := b) (by omega),
    Nat.mod_eq_of_lt (a := a * 2 ^ i + b) small, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (a := a * 2 ^ i) (by omega), ← Nat.shiftLeft_eq,
    Nat.shiftLeft_add_eq_or_of_lt low]

set_option maxRecDepth 65536 in
/-- The function has read four bytes of the height and calls compareScript. -/
theorem leads_judgeHeight {q : Nat → Word} {heap : Memory} (libs : HeightLibs G S)
    (jumps : Linked G.p BtcdJumpsRV64.image heap)
    (code : Linked G.p BtcdBlockContextRV64.image heap)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 8)], 7 * G.fee + 34, m⟩ (r 2 + 18446744073709551496#64)
      (G.deep + 464) [(r 2 + 18446744073709551496#64, 120), (r 2 + 8#64, 8)]
      [(r 2 + 18446744073709551496#64, 120), (r 2 + 8#64, 8)] [] (7 * G.fee + 34) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551496#64, 120))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread) {p : Word}
    (top : q 2 = r 2 + 18446744073709551496#64) (thread : q 27 = G.thread) (at11 : q 11 = p)
    (at12 : q 12 = BitVec.ofNat 64 script.length) (small : script.length < 2 ^ 63)
    (text : Text G S p script) (back : readLE heap (r 2 + 18446744073709551496#64) 8 = r 1)
    {a b c d : Nat} (la : a < 256) (lb : b < 256) (lc : c < 256) (ld : d < 256)
    (one : readLE heap (r 2 + 18446744073709551544#64) 1 = BitVec.ofNat 64 a)
    (two : readLE heap (r 2 + 18446744073709551545#64) 1 = BitVec.ofNat 64 b)
    (three : readLE heap (r 2 + 18446744073709551546#64) 1 = BitVec.ofNat 64 c)
    (four : readLE heap (r 2 + 18446744073709551547#64) 1 = BitVec.ofNat 64 d) {w : Nat}
    (word : d * 2 ^ 24 + (c * 2 ^ 16 + (b * 2 ^ 8 + a)) = w) :
    Leads G.p G.lib ⟨0x2faa14#64, q, heap⟩ (Returned G ⟨btcdRV64CoinbaseHeightBase, r, m⟩
      [(r 2 + 8#64, 8)] (7 * G.fee + 34) fun q _ =>
        (q 11 = 0#64 ∧ q 10 = BitVec.ofNat 64 w ∧
          pushInt64 (BitVec.ofNat 32 w).toInt <+: script) ∨
        (q 11 = ruleErrorTable ∧ ¬pushInt64 (BitVec.ofNat 32 w).toInt <+: script)) := by
  have still := now.world.still
  have skirts := now.skirts
  go_run 198
  rw [join_word (i := 8) la (by omega), join_word (i := 16) (by omega) (by omega),
    join_word (i := 24) (by omega) (by omega), word]
  have low := BitVec.le_toInt (BitVec.ofNat 32 w)
  have high := BitVec.toInt_lt (x := BitVec.ofNat 32 w)
  have height : (BitVec.ofNat 64 w).setWidth 32 =
      BitVec.ofInt 32 (BitVec.ofNat 32 w).toInt := by
    rw [BitVec.ofInt_toInt]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  go_run
  go_call leads_compareScript (v := (BitVec.ofNat 32 w).toInt) (script := script) libs jumps code _
    _ low high height _ _ small with u heap verdict
  by_cases good : pushInt64 (BitVec.ofNat 32 w).toInt <+: script
  · have nil := verdict.1 good
    go_run
    go_return
    refine .inl ⟨trivial, ?_, good⟩
    rw [BitVec.setWidth_ofNat_of_le (by decide), BitVec.setWidth_ofNat_of_le_of_lt (by decide)
      (by omega)]
  · have bad := verdict.2 good
    go_run
    go_return
    exact .inr ⟨trivial, good⟩

end BtcLean.Impl.ISA.RV64.Chain
