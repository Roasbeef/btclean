import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Regs
import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Scan
import BtcLean.Impl.ISA.RV64.Chain.LockValues

/-!
# The start and the end of `AddCoins`

Checked claims:

* `putEnd`: the function returns.
* `putFlag`: the function stores its frame and finds out whether the transaction is a
  coinbase.
* `putStart`: it goes to the first output, or it returns when there are no outputs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {coins : UtxoSet} {F F' : List (Word × Nat)}
  {i spent height : Nat} {m m₀ mid heap : Memory}

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem putEnd (site : PutSite V r tx coins height F m) (saved : PutSaved p lib cell r heap)
    (now : Watching V (r 2 - 16688#64, 16688) (r 10)
      (putFirst coins tx height tx.body.outputs.val.length) F m
      (putRoom V tx.body.outputs.val.length) F' heap)
    (u2 : u 2 = r 2 - 304#64) (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64AddCoinsBase + 358#64, u, heap⟩ (PutBack V r tx coins height F m) := by
  have link := site.link
  have stack := site.stack
  have code' := saved.code .addCoins
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg, host, code⟩ := id saved
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  replace now := fun _ : Unit => now
  clear site
  rv_run code'
  rv_run code'
  refine handed_back link rfl ?_ ?_ (now ()).step.keeps ⟨(now ()).step, F', (now ()).grown,
    (now ()).view⟩
  · rv_fact
  · rv_keeps

/-- The function has stored its frame and knows whether the transaction is a coinbase. -/
def PutReady (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word) (tx : Tx)
    (coins : UtxoSet) (F : List (Word × Nat)) (m : Memory) : State → Prop :=
  Reached (coreRV64AddCoinsBase + 62#64) fun u heap => u 2 = r 2 - 304#64 ∧ u 9 = r 11 ∧
    u 12 = r 12 ∧ u 20 = r 10 ∧ u 23 = 0#64 ∧ u 24 = baseFlag tx ∧ Keeps [3, 4] u r ∧
    PutSaved p lib cell r heap ∧ Watching V (r 2 - 16688#64, 16688) (r 10) coins F m 0 F heap

private theorem seqz_iff {x : Word} : (x + 1#64).toNat < 1 ↔ x = 18446744073709551615#64 := by
  refine ⟨fun h => ?_, ?_⟩
  · have : x + 1#64 = 0#64 := BitVec.eq_of_toNat_eq (Nat.lt_one_iff.mp h)
    bv_decide
  · rintro rfl
    decide

private theorem back_iff {a x : Word} (eq : a + (x + 18446744073709551512#64) = a) :
    x = BitVec.ofNat 64 104 := by
  bv_decide

set_option maxRecDepth 65536 in
/-- The coinbase test at the start of the function. -/
theorem putFlag (host : Host p lib cell m) (code : Linked p CoreCoinsRV64.image m)
    (site : PutSite V r tx coins height F m) :
    Leads p lib ⟨coreRV64AddCoinsBase, r, m⟩ (PutReady V lib cell r tx coins F m) := by
  obtain ⟨link, stack, taken, off, view, object, -, -, -, unchecked, -, -, -, -, -⟩ := site
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := object.inputs
  clear object
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have code' := code .addCoins
  rv_run code' 62 442
  refine leads_pause (known := fun mid => Changes [(r 2 - 120#64, 120)] m mid ∧
    PutSaved p lib cell r mid ∧ Rows p (InputAt p) 104 start tx.body.inputs.val mid)
      ⟨by region, ?_, rows⟩ ?_
  · constructor <;> rv_fact
  rintro mid ⟨stores, saved, rows⟩
  have part : Part (r 2 - 120#64, 120) (r 2 - 16688#64, 16688) := by region
  have still := changes_frozen (p := p) stores (by simpa using by region)
  have now := Watching.start (Q := (r 2 - 120#64, 120)) (S := (r 2 - 16688#64, 16688)) taken off
    view stores still part
  have coinbase := coinbase_point_iff rows
  clear stores still view first last
  replace now := fun _ : Unit => now
  have code' := saved.code .addCoins
  by_cases one : tx.body.inputs.val.length = 1
  · rw [ite_eq_left (by rw [one]; exact BitVec.add_zero _)]
    obtain ⟨shown', fixed'⟩ : Given p 8 (start, 104) := by
      have := rows.at (i := 0) (by omega)
      rw [Nat.mul_zero, BitVec.add_zero] at this
      exact this.record
    rv_run code' 474
    refine (leads_nullScan (b := start) (cur := 15) (fun i lt w same at_ => putScan saved.code
      shown' i lt w (by rw [same 13 (by decide)]; rv_fact) at_) (by rv_fact)).bind ?_
    rintro ⟨pc, q, out⟩ ⟨rfl, same, ⟨⟨at_, q24⟩, j, lt, other⟩ | ⟨at_, zeros⟩⟩
    all_goals dsimp only at at_ same
    all_goals subst at_
    all_goals have q2 : q 2 = r 2 - 304#64 := by rv_fact
    all_goals have q9 : q 9 = r 11 := by rv_fact
    all_goals have q11 : q 11 = start := by rv_fact
    all_goals have q12 : q 12 = r 12 := by rv_fact
    all_goals have q20 : q 20 = r 10 := by rv_fact
    all_goals have q23 : q 23 = 0#64 := by rv_fact
    all_goals have kept : Keeps [3, 4] q r := by rv_keeps
    · refine reached ⟨q2, q9, q12, q20, q23, ?_, kept, saved, now ()⟩
      rw [baseFlag, ite_eq_right fun yes => other ((coinbase.mp yes).2.1 j lt)]
      exact q24
    · obtain ⟨vout, number⟩ : ∃ v, readLE out (start + 32#64) 4 = v := ⟨_, rfl⟩
      have clip := clip_four out (start + 32#64)
      rw [number] at clip
      have mark := number_mark clip
      rv_run code' 62
      refine reached ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, ?_, by rv_keeps,
        saved, now ()⟩
      rw [baseFlag]
      dsimp only [Btcd.RiscV.put]
      have flag : (BitVec.signExtend 64 (BitVec.setWidth 32 vout) + 1#64).toNat < 1 ↔
          tx.Coinbase := by
        rw [coinbase, seqz_iff, mark]
        exact ⟨fun eq => ⟨one, zeros, number.trans eq⟩, fun all => number.symm.trans all.2.2⟩
      exact ite_congr (propext flag) (fun _ => rfl) fun _ => rfl
  · rw [ite_eq_right fun eq => one (by
      have := congrArg BitVec.toNat (back_iff eq)
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega)]
    refine reached ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, ?_, by rv_keeps,
      saved, now ()⟩
    rw [baseFlag, ite_eq_right fun yes => one (coinbase.mp yes).1]
    rv_fact

private theorem double_word (high : height < 2 ^ 31) :
    ((BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 height) <<< 1)).setWidth
      32).setWidth 64 = BitVec.ofNat 64 (2 * height) := by
  have small : BitVec.ofNat 64 height < 2147483648#64 := by
    rw [BitVec.lt_def, toNat_small (by omega)]
    exact high
  rw [BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 height = x at small ⊢
  bv_decide

private theorem stay_iff {a x : Word} (eq : a + x = a) : x = BitVec.ofNat 64 0 := by
  bv_decide

set_option maxRecDepth 65536 in
/-- The function goes to the first output, or it returns. -/
theorem putStart (host : Host p lib cell m) (code : Linked p CoreCoinsRV64.image m)
    (site : PutSite V r tx coins height F m) :
    Leads p lib ⟨coreRV64AddCoinsBase, r, m⟩ fun t => PutBack V r tx coins height F m t ∨
      0 < tx.body.outputs.val.length ∧ PutLoop V lib cell r tx coins height F m 0 t := by
  refine (putFlag host code site).bind ?_
  rintro ⟨pc, u, heap⟩ ⟨at_, u2, u9, u12, u20, u23, u24, kept, saved, now⟩
  dsimp only at at_ u2 u9 u12 u20 u23 u24 kept saved now
  subst at_
  have stack := site.stack
  have high := site.high
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := (site.object.frozen now.same).outputs
  replace now := fun _ : Unit => now
  have code' := saved.code .addCoins
  rv_run code' 102 358
  by_cases empty : tx.body.outputs.val.length = 0
  · rw [ite_eq_left (by rw [empty]; exact BitVec.add_zero _)]
    have all : putFirst coins tx height tx.body.outputs.val.length = coins := by rw [empty]; rfl
    have none : putRoom V tx.body.outputs.val.length = 0 := by
      rw [empty, putRoom, Nat.zero_mul]
    exact (putEnd site saved (by rw [all, none]; exact now ()) (by rv_fact) (by rv_keeps)).mono
      fun _ => .inl
  · rw [ite_eq_right fun eq => empty (by
      have := congrArg BitVec.toNat (stay_iff eq)
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega)]
    rv_run code' 102
    have tall := site.tall
    refine leads_pause (known := fun mid => Changes [(r 2 - 296#64, 12)] heap mid ∧
      PutWords r height mid) ⟨by region, by rv_fact, ?_⟩ ?_
    · rw [tall]
      have double := double_word high
      rv_fact
      rw [BitVec.ushiftRight_zero]
      exact double
    rintro mid ⟨stores, words⟩
    have part : Part (r 2 - 296#64, 12) (r 2 - 16688#64, 16688) := by region
    have own : H.Owned heap (r 2 - 296#64) 12 := taken_part (now ()).mine part
    have still := changes_frozen (p := p) stores (by simpa using by region)
    have flag : baseFlag tx &&& 1#64 = baseFlag tx := by
      unfold baseFlag
      split <;> rfl
    refine .done (.inr ⟨Nat.pos_of_ne_zero empty, rfl, ?_, saved.copied still (changes_copy stores
      (by simpa using by region)), words, F, ?_⟩)
    · constructor
      case kept => dsimp only; rv_keeps
      case u26 =>
        rv_fact
        exact flag
      all_goals rv_fact
    · have zero : putRoom V 0 = 0 := Nat.zero_mul _
      rw [putFirst_zero, zero]
      exact (now ()).beside (Since.changes stores (by simpa using own)) still (by simpa using part)

end BtcLean.Impl.ISA.RV64.Chain
