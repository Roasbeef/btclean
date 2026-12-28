import BtcLean.Chainstate.Unspendable
import BtcLean.Impl.ISA.BlockImages.CoreDisconnectAMD64
import BtcLean.Impl.ISA.RV64.Chain.Objects.OutputAt
import BtcLean.Impl.ISA.X86.Chain.Disconnect.OutState

/-!
# Which outputs `DisconnectBlock` takes out of the view

An output with an unspendable script has no coin, so the loop skips it.

Checked claims:

* `leads_spendable`: the code takes the branch that `Script.isUnspendable` says.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE readByte)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (OutputAt)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs b : Word} {r u : Nat → Word} {f : Flags}
  {o : Nat} {out : TxOut} {m : Memory} {post : State → Prop}

/-- A script is unspendable if it starts with `OP_RETURN` or is very long. -/
private theorem spendable_iff (script : Script) : script.isUnspendable = true ↔
    (∃ pos : 0 < script.code.val.length, script.code.val[0].toBitVec = 106#8) ∨
      10000 < script.code.val.length := by
  rw [Script.isUnspendable_iff, List.head?_eq_getElem?, List.getElem?_eq_some_iff]
  refine or_congr_left (exists_congr fun pos => ?_)
  rw [← UInt8.toBitVec_inj]
  rfl

set_option maxRecDepth 65536 in
/-- At the head of the loop the code tests whether the output `o` has a coin. -/
theorem leads_spendable (code : Linked p CoreDisconnectAMD64.image m)
    (stack : Owned (reads p) (writes p) 16 (disconnectStack r))
    (u2 : u 2 = b) (u5 : u 5 = r 4 - 8#64) (df : Forward u)
    (slot : readLE m (r 4 - 400#64) 8 = BitVec.ofNat 64 o)
    (object : OutputAt (user p) (b + BitVec.ofNat 64 (40 * o)) out m)
    (yes : out.scriptPubKey.isUnspendable = false → ∀ v g,
      Keeps [2, 4, 5, 12, 13, 14, 15] v u → v 3 = BitVec.ofNat 64 (40 * o) → Forward v →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 485#64, v, g, m, fs⟩ post)
    (no : out.scriptPubKey.isUnspendable = true → ∀ v g,
      Keeps [2, 4, 5, 12, 13, 14, 15] v u → Forward v →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 408#64, v, g, m, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 448#64, u, f, m, fs⟩ post := by
  have code' := code .disconnectBlock
  unfold disconnectStack at stack
  have record : Shown (reads p) 8 (b + BitVec.ofNat 64 (40 * o), 40) := object.record.shown
  have forty : (BitVec.ofNat 64 o + BitVec.ofNat 64 o <<< 2) <<< 3 =
      BitVec.ofNat 64 (40 * o) := by
    rw [BitVec.ofNat_mul]
    generalize BitVec.ofNat 64 o = x
    bv_decide
  have size : b + BitVec.ofNat 64 (40 * o) + 36#64 = b + (BitVec.ofNat 64 (40 * o) + 36#64) := by
    rw [BitVec.add_assoc]
  x_run code'
  rw [forty, ← size]
  obtain ⟨data, storage, bytes⟩ := object.script.stored
  have small := object.script.small
  have field : b + BitVec.ofNat 64 (40 * o) + 8#64 + 28#64 =
      b + BitVec.ofNat 64 (40 * o) + 36#64 := by rw [BitVec.add_assoc _ 8#64]; rfl
  have stored : (readLE m (b + BitVec.ofNat 64 (40 * o) + 36#64) 4 =
        BitVec.ofNat 64 out.scriptPubKey.code.val.length ∧
      out.scriptPubKey.code.val.length ≤ 28 ∧ b + BitVec.ofNat 64 (40 * o) + 8#64 = data) ∨
      (readLE m (b + BitVec.ofNat 64 (40 * o) + 36#64) 4 =
        BitVec.ofNat 64 (out.scriptPubKey.code.val.length + 29) ∧
        readLE m (b + BitVec.ofNat 64 (40 * o) + 8#64) 8 = data) := by
    rw [← field]
    exact storage
  have narrow (k : Nat) (fit : k < 2 ^ 32) :
      (BitVec.setWidth 32 (BitVec.ofNat 64 k)).toNat = k := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have rule := spendable_iff out.scriptPubKey
  have head : ∀ pos : 0 < out.scriptPubKey.code.val.length,
      BitVec.setWidth 8 (readLE m data 1) = out.scriptPubKey.code.val[0].toBitVec := by
    intro pos
    have one := bytes.same 0 pos
    rw [Tokenizer.word, BitVec.add_zero] at one
    rw [readByte, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, one]
  rcases stored with ⟨eq, le, at_⟩ | ⟨eq, ptr⟩
  · rw [eq, narrow _ (by omega), ite_eq_right (by omega : ¬28 <
      out.scriptPubKey.code.val.length)]
    x_run code'
    by_cases zero : out.scriptPubKey.code.val.length = 0
    · have word : BitVec.setWidth 32 (BitVec.ofNat 64 out.scriptPubKey.code.val.length) = 0#32 := by
        rw [zero]
        rfl
      rw [ite_eq_left word]
      have spendable : out.scriptPubKey.isUnspendable = false := by
        refine Bool.eq_false_iff.mpr fun bad => ?_
        rcases rule.mp bad with ⟨pos, -⟩ | long <;> omega
      refine yes spendable _ _ (fun j mem => ?_) (by x_fact) (by x_fact)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> x_fact
    · have word : BitVec.setWidth 32 (BitVec.ofNat 64 out.scriptPubKey.code.val.length) ≠ 0#32 := by
        intro same
        have := congrArg BitVec.toNat same
        rw [narrow _ (by omega)] at this
        exact zero this
      have pos : 0 < out.scriptPubKey.code.val.length := by omega
      have first := head pos
      rw [← at_] at first
      rw [ite_eq_right word]
      x_run code'
      rw [← BitVec.add_assoc, first]
      by_cases op : out.scriptPubKey.code.val[0].toBitVec = 106#8
      · rw [ite_eq_left op]
        have unspendable : out.scriptPubKey.isUnspendable = true := rule.mpr (.inl ⟨pos, op⟩)
        refine no unspendable _ _ (fun j mem => ?_) (by x_fact)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> x_fact
      · rw [ite_eq_right op]
        have spendable : out.scriptPubKey.isUnspendable = false := by
          refine Bool.eq_false_iff.mpr fun bad => ?_
          rcases rule.mp bad with ⟨_, starts⟩ | long
          · exact op starts
          · omega
        refine yes spendable _ _ (fun j mem => ?_) (by x_fact) (by x_fact)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> x_fact
  · rw [eq, narrow _ (by omega),
      ite_eq_left (by omega : 28 < out.scriptPubKey.code.val.length + 29)]
    x_run code'
    by_cases zero : out.scriptPubKey.code.val.length = 0
    · have word : BitVec.setWidth 32 (BitVec.ofNat 64
          (out.scriptPubKey.code.val.length + 29)) = 29#32 := by
        rw [zero]
        rfl
      rw [ite_eq_left word]
      have spendable : out.scriptPubKey.isUnspendable = false := by
        refine Bool.eq_false_iff.mpr fun bad => ?_
        rcases rule.mp bad with ⟨pos, -⟩ | long <;> omega
      refine yes spendable _ _ (fun j mem => ?_) (by x_fact) (by x_fact)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> x_fact
    · have word : BitVec.setWidth 32 (BitVec.ofNat 64
          (out.scriptPubKey.code.val.length + 29)) ≠ 29#32 := by
        intro same
        have := congrArg BitVec.toNat same
        rw [narrow _ (by omega)] at this
        exact zero (by simpa using this)
      have pos : 0 < out.scriptPubKey.code.val.length := by omega
      have first := head pos
      have shown : Shown (reads p) 1 (data, out.scriptPubKey.code.val.length) := bytes.given.shown
      rw [ite_eq_right word]
      x_run code'
      rw [first]
      by_cases op : out.scriptPubKey.code.val[0].toBitVec = 106#8
      · rw [ite_eq_left op]
        have unspendable : out.scriptPubKey.isUnspendable = true := rule.mpr (.inl ⟨pos, op⟩)
        refine no unspendable _ _ (fun j mem => ?_) (by x_fact)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> x_fact
      · rw [ite_eq_right op]
        x_run code'
        have length : (BitVec.setWidth 32
            (BitVec.ofNat 64 (out.scriptPubKey.code.val.length + 29)) - 29#32).toNat =
            out.scriptPubKey.code.val.length := by
          have add : BitVec.setWidth 32 (BitVec.ofNat 64 (out.scriptPubKey.code.val.length + 29)) =
              BitVec.ofNat 32 out.scriptPubKey.code.val.length + 29#32 := by
            rw [BitVec.setWidth_ofNat_of_le (by decide), BitVec.ofNat_add]
          rw [add, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [length]
        by_cases long : 10000 < out.scriptPubKey.code.val.length
        · rw [ite_eq_right (by omega : ¬out.scriptPubKey.code.val.length ≤ 10000)]
          have unspendable : out.scriptPubKey.isUnspendable = true := rule.mpr (.inr long)
          refine no unspendable _ _ (fun j mem => ?_) (by x_fact)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> x_fact
        · rw [ite_eq_left (by omega : out.scriptPubKey.code.val.length ≤ 10000)]
          have spendable : out.scriptPubKey.isUnspendable = false := by
            refine Bool.eq_false_iff.mpr fun bad => ?_
            rcases rule.mp bad with ⟨_, starts⟩ | over
            · exact op starts
            · exact long over
          refine yes spendable _ _ (fun j mem => ?_) (by x_fact) (by x_fact)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> x_fact

end BtcLean.Impl.ISA.X86.Chain
