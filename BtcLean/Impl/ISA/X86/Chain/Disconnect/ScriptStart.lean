import BtcLean.Impl.ISA.BlockImages.CoreDisconnectAMD64
import BtcLean.Impl.ISA.RV64.Chain.Objects.OutputAt
import BtcLean.Impl.ISA.X86.Chain.Disconnect.OutState

/-!
# Where the two scripts are

After `SpendCoin`, `DisconnectBlock` compares the amount of the coin with that of the output,
and finds the contents of the two scripts. Each script is in its object or in a block.

Checked claims:

* `leads_scripts`: the code reaches the comparison of the bytes with the addresses of the two
  contents.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (BytesAt OutputAt Spells TempCoin)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs t a b d : Word}
  {r u : Nat → Word} {f : Flags} {coin : Coin} {out : TxOut} {m : Memory} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The coin at `r4 - 120` has the amount and the script of the output at `a`. The code finds
the contents of the output's script at some address `data`. -/
theorem leads_scripts (code : Linked p CoreDisconnectAMD64.image m)
    (stack : Owned (reads p) (writes p) 16 (disconnectStack r))
    (u3 : u 3 = a - b) (u4 : u 4 = r 4 - 456#64) (u5 : u 5 = r 4 - 8#64) (u12 : u 12 = t)
    (df : Forward u) (al : (u 0).setWidth 8 = 1#8)
    (header : Shown (reads p) 8 (t + 24#64, 8)) (begin : readLE m (t + 24#64) 8 = b)
    (object : OutputAt (user p) a out m)
    (popped : TempCoin (user p) H (r 4 - 120#64) coin d m) (same : coin.output = out)
    (next : ∀ data v g, BytesAt (user p) data out.scriptPubKey.code.val m → v 0 = d →
      v 3 = data → v 2 = data + BitVec.ofNat 64 out.scriptPubKey.code.val.length →
      v 1 = readLE m (r 4 - 84#64) 4 → Keeps [4, 5, 12, 13, 14, 15] v u → Forward v →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 809#64, v, g, m, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 575#64, u, f, m, fs⟩ post := by
  have code' := code .disconnectBlock
  unfold disconnectStack at stack
  have df' := df
  have value : readLE m (r 4 - 120#64) 8 = out.value.toBitVec := by
    rw [popped.value, same]
  have record : Shown (reads p) 8 (a - b + b, 40) := by
    rw [BitVec.sub_add_cancel]
    exact object.record.shown
  have amount := object.value
  have length : coin.output.scriptPubKey.code.val = out.scriptPubKey.code.val := by rw [same]
  have small := object.script.small
  x_run code'
  rw [al]
  rw [ite_eq_right (show (1#8 : BitVec 8) ≠ 0#8 by decide)]
  x_run code'
  rw [BitVec.sub_add_cancel, ite_eq_left amount]
  have value36 : Shown (reads p) 8 (a, 40) := object.record.shown
  have esi : readLE m (r 4 - 84#64) 4 = BitVec.ofNat 64 (if out.scriptPubKey.code.val.length ≤ 28
      then out.scriptPubKey.code.val.length else out.scriptPubKey.code.val.length + 29) := by
    rw [← length, ← popped.script.size]
    congr 1
    bv_omega
  x_run code'
  obtain ⟨data, storage, bytes⟩ := object.script.stored
  have narrow (k : Nat) (fit : k < 2 ^ 32) :
      (BitVec.setWidth 32 (BitVec.ofNat 64 k)).toNat = k := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have extended : BitVec.signExtend 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 out.scriptPubKey.code.val.length)) =
      BitVec.ofNat 64 out.scriptPubKey.code.val.length := by
    have positive : (BitVec.setWidth 32 (BitVec.ofNat 64
        out.scriptPubKey.code.val.length)).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, narrow _ (by omega)]
      omega
    rw [BitVec.signExtend_eq_setWidth_of_msb_false positive]
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_setWidth, narrow _ (by omega), BitVec.toNat_ofNat]
  have back : BitVec.setWidth 32 (BitVec.ofNat 64 (out.scriptPubKey.code.val.length + 29) +
      18446744073709551587#64) =
      BitVec.setWidth 32 (BitVec.ofNat 64 out.scriptPubKey.code.val.length) := by
    rw [show (18446744073709551587#64 : Word) = -29#64 from rfl, BitVec.ofNat_add,
      ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
  have field : a + 8#64 + 28#64 = a + 36#64 := by rw [BitVec.add_assoc]; rfl
  have stored : (readLE m (a + 36#64) 4 = BitVec.ofNat 64 out.scriptPubKey.code.val.length ∧
      out.scriptPubKey.code.val.length ≤ 28 ∧ a + 8#64 = data) ∨
      (readLE m (a + 36#64) 4 = BitVec.ofNat 64 (out.scriptPubKey.code.val.length + 29) ∧
        readLE m (a + 8#64) 8 = data) := by
    rw [← field]
    exact storage
  by_cases short : out.scriptPubKey.code.val.length ≤ 28
  · have coinShort : d = r 4 - 112#64 := by
      rcases popped.script.place with ⟨-, at_⟩ | ⟨long, -⟩
      · rw [at_]
        bv_omega
      · rw [length] at long
        omega
    rw [ite_eq_left short, narrow _ (by omega), ite_eq_right (by omega : ¬28 <
      out.scriptPubKey.code.val.length)]
    x_run code'
    rcases stored with ⟨size, -, at_⟩ | ⟨size, ptr⟩
    · rw [size, narrow _ (by omega), ite_eq_right (by omega : ¬28 <
        out.scriptPubKey.code.val.length)]
      x_run code' 809
      x_run code' 809
      have coinData : d = r 4 - 112#64 := coinShort
      subst at_
      refine next _ _ _ bytes ?_ ?_ ?_ ?_ ?_ ?_
      · x_fact
        rw [coinData]
        bv_omega
      · x_fact
      · x_fact
      · x_fact
        rw [ite_eq_left short]
      · simp only [Keeps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
          and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> x_fact
      · x_fact
    · rw [size, narrow _ (by omega),
        ite_eq_left (by omega : 28 < out.scriptPubKey.code.val.length + 29)]
      have equal : BitVec.setWidth 32 (BitVec.ofNat 64
          (out.scriptPubKey.code.val.length + 29)) - 29#32 =
          BitVec.setWidth 32 (BitVec.ofNat 64 out.scriptPubKey.code.val.length) := by
        rw [BitVec.ofNat_add, BitVec.setWidth_add _ _ (by decide)]
        exact BitVec.add_sub_cancel _ _
      x_run code'
      rw [ite_eq_left equal]
      x_run code' 809
      have coinData : d = r 4 - 112#64 := coinShort
      refine next _ _ _ bytes ?_ ?_ ?_ ?_ ?_ ?_
      · x_fact
        rw [coinData]
        bv_omega
      · x_fact
      · x_fact
        rw [extended, BitVec.add_comm]
      · x_fact
        rw [ite_eq_left short]
      · simp only [Keeps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
          and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> x_fact
      · x_fact
  · have long : 28 < out.scriptPubKey.code.val.length := by omega
    rw [ite_eq_right short, narrow _ (by omega),
      ite_eq_left (by omega : 28 < out.scriptPubKey.code.val.length + 29)]
    x_run code'
    rcases stored with ⟨-, le, -⟩ | ⟨size, ptr⟩
    · exact absurd le short
    rw [size, narrow _ (by omega),
      ite_eq_left (by omega : 28 < out.scriptPubKey.code.val.length + 29)]
    x_run code' 809
    x_run code' 809
    have coinData : readLE m (r 4 - 112#64) 8 = d := by
      rcases popped.script.place with ⟨le, -⟩ | ⟨-, ptr', -⟩
      · rw [length] at le
        omega
      · exact (congrArg (readLE m · 8) (by bv_omega)).trans ptr'
    refine next _ _ _ bytes ?_ ?_ ?_ ?_ ?_ ?_
    · x_fact
    · x_fact
    · x_fact
      rw [back, extended, BitVec.add_comm]
    · x_fact
      rw [ite_eq_right short]
    · simp only [Keeps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> x_fact
    · x_fact

end BtcLean.Impl.ISA.X86.Chain
