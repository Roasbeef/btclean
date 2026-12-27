import BtcLean.Impl.ISA.RV64.Chain.Coins.InputSum
import BtcLean.Impl.ISA.RV64.Chain.Coins.NullScan
import BtcLean.Impl.ISA.RV64.Chain.Coins.Viewing
import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.RV64.Chain.PayToScriptHash
import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.HashScan
import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.Site

/-!
# The start and the end of `GetP2SHSigOpCount`

The function returns 0 for a coinbase. Otherwise it goes over the inputs.

Checked claims:

* `hashStart`: the function returns 0, or it goes on with a transaction that is
  not a coinbase and has inputs.
* `hashEnd`: the end of the function gives the count to the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {coins : List Coin}
  {F F' : List (Word × Nat)} {i n spent cost : Nat} {m heap : Memory}

/-- A number of 32 bits has all bits set when its extension has. -/
theorem number_mark {v : Word} (clip : (v.setWidth 32).setWidth 64 = v) :
    BitVec.signExtend 64 (BitVec.setWidth 32 v) = 18446744073709551615#64 ↔ v = 4294967295#64 := by
  constructor <;> intro eq <;> bv_decide

/-- What the function returns: the count `n` as a 32 bit number. -/
def HashBack (V : CoinView p H) (r : Nat → Word) (utxos : UtxoSet) (F : List (Word × Nat))
    (cost n : Nat) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64GetP2SHSigOpCountBase, r, m⟩ (F ++ [(r 2 - 65648#64, 65648)]) fun q heap =>
    q 10 = sx (word n) ∧ Through H F [(r 2 - 65648#64, 65648)] cost m heap ∧
      ∃ F', Grown H m F F' ∧ V.holds (r 11) utxos F' heap

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem hashEnd (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 65648#64, 65648))
    (now : Viewing V lib cell r (r 2 - 65648#64, 65648) (r 11) utxos F m spent F' heap)
    (few : spent ≤ cost) (u2 : u 2 = r 2 - 112#64) (u22 : u 22 = cell) (u21 : u 21 = sx (word n))
    (kept : Keeps [3, 4, 26, 27] u r) :
    Leads p lib ⟨coreRV64GetP2SHSigOpCountBase + 222#64, u, heap⟩
      (HashBack V r utxos F cost n m) := by
  have code' := now.saved.code .getP2SHSigOpCount
  obtain ⟨host, _, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg⟩ := id now.saved
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  replace now := fun _ : Unit => now
  rv_run code'
  rv_run code'
  refine handed_back link rfl ?_ ?_ (now ()).step.keeps ⟨?_, (now ()).step.less few, F',
    (now ()).grown, (now ()).view⟩
  · rv_fact
  · rv_keeps
  · rv_fact

/-- The function goes over the inputs. -/
def HashReady (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word) (b : Word)
    (utxos : UtxoSet) (F : List (Word × Nat)) (m : Memory) : State → Prop :=
  Reached (coreRV64GetP2SHSigOpCountBase + 60#64) fun u heap => u 2 = r 2 - 112#64 ∧
    u 8 = r 10 ∧ u 9 = r 11 ∧ u 13 = b ∧ u 22 = cell ∧ Keeps [3, 4, 26, 27] u r ∧
    Viewing V lib cell r (r 2 - 65648#64, 65648) (r 11) utxos F m 0 F heap

set_option maxRecDepth 65536 in
/-- The coinbase test at the start of the function. -/
theorem hashStart (host : Host p lib cell m) (code : Linked p CoreConnectRV64.image m)
    (callees : Linked p CoreBlockRV64.image m)
    (site : CostSite V r (r 2 - 65648#64, 65648) tx utxos coins F m) :
    Leads p lib ⟨coreRV64GetP2SHSigOpCountBase, r, m⟩ fun t =>
      HashBack V r utxos F cost 0 m t ∧ (tx.Coinbase ∨ tx.body.inputs.val.length = 0) ∨
        HashReady V lib cell r (readLE m (r 10) 8) utxos F m t ∧ ¬tx.Coinbase ∧
          0 < tx.body.inputs.val.length := by
  obtain ⟨link, stack, taken, off, object, inverses, view, found, count, small⟩ := site
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := object.inputs
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have code' := code .getP2SHSigOpCount
  rw [first]
  rv_run code' 58 170
  refine leads_pause (known := fun mid => Changes [(r 2 - 112#64, 112)] m mid ∧
    InputSaved p lib cell r mid ∧ Rows p (InputAt p) 104 start tx.body.inputs.val mid)
      ⟨by region, ?_, rows⟩ ?_
  · constructor <;> rv_fact
  rintro mid ⟨stores, saved, rows⟩
  have part : Part (r 2 - 112#64, 112) (r 2 - 65648#64, 65648) := by region
  have still := changes_frozen (p := p) stores (by simpa using by region)
  have step := Since.changes (H := H) stores (by simpa using taken_part taken part)
  have now : Viewing V lib cell r (r 2 - 65648#64, 65648) (r 11) utxos F m 0 F mid := {
    frame := by region
    taken := taken
    off := off
    saved := saved
    step := (step.parts (T := [(r 2 - 65648#64, 65648)]) (by simpa using part)).beside
    same := still
    grown := .refl
    view := V.after view step still (by
      simpa using fun a n mem => ((off (a, n) mem).mono_right part).symm) }
  rw [add_sub_cancel_word]
  have coinbase := coinbase_iff rows
  clear stores still step view first last
  have finish (q : Nat → Word) (none : tx.Coinbase ∨ tx.body.inputs.val.length = 0)
      (q2 : q 2 = r 2 - 112#64) (q22 : q 22 = cell) (q21 : q 21 = 0#64)
      (kept : Keeps [3, 4, 26, 27] q r) :
      Leads p lib ⟨coreRV64GetP2SHSigOpCountBase + 222#64, q, mid⟩ fun t =>
        HashBack V r utxos F cost 0 m t ∧ (tx.Coinbase ∨ tx.body.inputs.val.length = 0) ∨
          HashReady V lib cell r start utxos F m t ∧ ¬tx.Coinbase ∧
            0 < tx.body.inputs.val.length :=
    (hashEnd link stack now (Nat.zero_le _) q2 q22 (by rw [q21]; rfl) kept).mono fun _ done =>
      .inl ⟨done, none⟩
  replace now := fun _ : Unit => now
  have code' := saved.code .getP2SHSigOpCount
  by_cases one : tx.body.inputs.val.length = 1
  · rw [ite_eq_left (by rw [one])]
    obtain ⟨shown', fixed'⟩ : Given p 8 (start, 104) := by
      have := rows.at (i := 0) (by omega)
      rw [Nat.mul_zero, BitVec.add_zero] at this
      exact this.record
    rv_run code' 202
    refine (leads_scan (b := start) (cur := 15) (fun i lt w same at_ => hashScan saved.code shown'
      i lt w (by rw [same 12 (by decide)]; rv_fact) at_) (by rv_fact)).bind ?_
    rintro ⟨pc, q, out⟩ ⟨rfl, same, ⟨at_, j, lt, other⟩ | ⟨at_, zeros⟩⟩
    all_goals dsimp only at at_ same
    all_goals subst at_
    all_goals have q2 : q 2 = r 2 - 112#64 := by rv_fact
    all_goals have q8 : q 8 = r 10 := by rv_fact
    all_goals have q9 : q 9 = r 11 := by rv_fact
    all_goals have q13 : q 13 = start := by rv_fact
    all_goals have q22 : q 22 = cell := by rv_fact
    all_goals have kept : Keeps [3, 4, 26, 27] q r := by rv_keeps
    · exact .done (.inr ⟨⟨rfl, q2, q8, q9, q13, q22, kept, now ()⟩,
        fun yes => other ((coinbase.mp yes).2.1 j lt), by omega⟩)
    · obtain ⟨vout, number⟩ : ∃ v, readLE out (start + 32#64) 4 = v := ⟨_, rfl⟩
      have clip := clip_four out (start + 32#64)
      rw [number] at clip
      have mark := number_mark clip
      rv_run code' 60 220
      refine leads_branch (fun yes => ?_) fun no => ?_
      · rv_run code' 222
        exact finish _ (.inl (coinbase.mpr ⟨one, zeros, number.trans (mark.mp yes)⟩)) (by rv_fact)
          (by rv_fact) (by rv_fact) (by rv_keeps)
      · exact .done (.inr ⟨⟨rfl, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by dsimp only; rv_keeps, now ()⟩,
          fun yes => no (mark.mpr (number.symm.trans (coinbase.mp yes).2.2)), by omega⟩)
  · rw [ite_eq_right fun eq => one (by
      have := congrArg BitVec.toNat eq
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega)]
    rv_run code' 60 220
    by_cases empty : tx.body.inputs.val.length = 0
    · rw [ite_eq_left (by rw [empty])]
      rv_run code' 222
      exact finish _ (.inr empty) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
    · rw [ite_eq_right fun eq => empty (by
        have := congrArg BitVec.toNat eq
        rw [toNat_small (by omega), toNat_small (by omega)] at this
        omega)]
      exact .done (.inr ⟨⟨rfl, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by dsimp only; rv_keeps, now ()⟩, fun yes => one (coinbase.mp yes).1, by omega⟩)

end BtcLean.Impl.ISA.RV64.Chain
