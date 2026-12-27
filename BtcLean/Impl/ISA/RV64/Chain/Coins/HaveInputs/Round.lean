import BtcLean.Impl.ISA.RV64.Chain.Coins.FetchCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.HaveInputs.Regs
import BtcLean.Impl.ISA.RV64.Chain.Coins.HaveInputs.Start
import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.NameRegs
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes

/-!
# One input in `HaveInputs`

The compiler has put `HaveCoin` into the loop. It asks for the entry of the cache and
looks at the amount of its coin.

Checked claims:

* `haveRound`: the function returns the answer, or it goes on with the next input.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {F F' : List (Word × Nat)}
  {i spent : Nat} {m m₀ mid heap : Memory}

/-- The loop is in front of the input `i`. -/
def HaveLoop (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word) (b : Word)
    (tx : Tx) (utxos : UtxoSet) (F : List (Word × Nat)) (m : Memory) (i : Nat) : State → Prop :=
  Reached (coreRV64HaveInputsBase + 124#64) fun u heap => HaveRegs cell i r u ∧ u 12 = b ∧
    u 14 = BitVec.ofNat 64 i ∧ FirstHeld utxos tx i ∧ HaveSaved p lib cell r heap ∧
    ∃ F', Watching V (r 2 - 65600#64, 65600) (r 10) utxos F m (i * V.cost) F' heap

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem haveRound (fetch : FetchesCoins V lib m) (site : HaveSite V r tx utxos F m)
    (plain : ¬tx.Coinbase) (lt : i < tx.body.inputs.val.length) (start : readLE m (r 11) 8 = b)
    {t : State} (now : HaveLoop V lib cell r b tx utxos F m i t) :
    Leads p lib t fun t =>
      HaveBack V r utxos F (tx.body.inputs.val.length * V.cost) (tx.inputCoins? utxos).isSome m t ∨
      i + 1 < tx.body.inputs.val.length ∧ HaveLoop V lib cell r b tx utxos F m (i + 1) t := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, regs, u12, u14, held, saved, F', now⟩ := now
  dsimp only at at_ regs u12 u14 saved now
  subst at_
  have stack := site.stack
  have count := site.count
  have rows : Rows p (InputAt p) 104 b tx.body.inputs.val heap := by
    obtain ⟨-, s, first, -, -, rows⟩ := (site.object.frozen now.same).inputs
    have begin_ := site.object.inputs.header.first now.same 8 (by decide)
    rwa [show s = b by rw [← first, begin_, start]] at rows
  have row := rows.at lt
  obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, u23, kept⟩ := id regs
  have code' := saved.code .haveInputs
  obtain ⟨table, tableShown, tableAt, entryShown, entry⟩ := V.virtual now.view
  rv_run code'
  rv_run code'
  rw [BitVec.mul_comm, ← BitVec.ofNat_mul]
  have fixed := row.record.fixed
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id saved.host
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64HaveInputsBase + 148#64 := by subst regs'; rfl
  have w10 : w 10 = r 10 := by subst regs'; rv_fact
  have w11 : w 11 = b + BitVec.ofNat 64 (104 * i) := by subst regs'; rv_fact
  have wregs : HaveRegs cell i r w := by
    subst regs'
    constructor <;> rv_fact
  clear regs' u12 u14
  have w2 := wregs.u2
  have below : w 2 - 65504#64 = r 2 - 65600#64 := by rw [w2, BitVec.sub_sub]; rfl
  have low : Part (r 2 - 65600#64, 65504) (r 2 - 65600#64, 65600) := by region
  have part : Part (r 2 - 96#64, 96) (r 2 - 65600#64, 65600) := by region
  have most : (i + 1) * V.cost ≤ tx.body.inputs.val.length * V.cost := Nat.mul_le_mul_right _ lt
  rw [Nat.succ_mul] at most
  refine leads_fetch (o := tx.body.inputs.val[i].prevout) fetch now.same (now.site (n := 65504)
    (stack := by rw [below]; region) (part := by rw [below]; exact low)
    (link := by rw [w1]; decide) (w10 := w10) (point := by rw [w11]; exact row.point)
    (fixed := by rw [w11]; exact fun x hit => fixed x (Part.head (by decide) x hit)) site.room
    most) keep ?_
  intro q out F'' q2 kept' still step grown view shown
  rw [w1]
  rw [below, w10] at step
  have copy : Copy heap out (r 2 - 96#64) (r 2 - 96#64) 96 :=
    now.copy step part (by simpa using by region)
  replace saved := saved.copied still copy
  replace now := now.access step still grown (w10 ▸ view) (by simpa using low)
  obtain ⟨a, q10⟩ : ∃ a, q 10 = a := ⟨_, rfl⟩
  rw [q10] at shown
  have regs : HaveRegs cell i r q := by
    obtain ⟨w2, w8, w9, w18, w19, w20, w21, w22, w23, kept⟩ := wregs
    constructor
    case kept => exact fun k mem => (kept' k (by revert k; decide)).trans (kept k mem)
    all_goals rv_fact
  clear kept' wregs w10 w11 w1 w2 q2 grown view step copy rows row still tableAt entry
  obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, u23, kept⟩ := id regs
  have code' := saved.code .haveInputs
  have missing (none : utxos.lookup tx.body.inputs.val[i].prevout = none) (x : Nat → Word)
      (same : Keeps [2, 3, 4, 19, 24, 25, 26, 27] x q) :
      Leads p lib ⟨coreRV64HaveInputsBase + 150#64, x, out⟩ fun t =>
        HaveBack V r utxos F (tx.body.inputs.val.length * V.cost) (tx.inputCoins? utxos).isSome
          m t ∨
        i + 1 < tx.body.inputs.val.length ∧ HaveLoop V lib cell r b tx utxos F m (i + 1) t := by
    have kept : Keeps [3, 4, 24, 25, 26, 27] x r := by rv_keeps
    rv_run code' 152
    rw [one_missing plain lt none]
    exact (haveEnd (all := false) site.link stack saved now most (by rv_fact) (by rv_fact)
      (by rv_fact; rfl) (by rv_keeps)).mono fun _ => .inl
  rv_run code' 150
  rcases shown with ⟨zero, none⟩ | ⟨some, coin⟩
  · rw [ite_eq_left zero]
    exact missing none _ (fun _ _ => rfl)
  rw [ite_eq_right some]
  obtain ⟨-, coin⟩ := coin
  cases found : utxos.lookup tx.body.inputs.val[i].prevout with
  | none =>
    rw [found] at coin
    obtain ⟨coinShown, -, value⟩ := coin
    rv_run code' 150
    exact missing found _ (by rv_keeps)
  | some coin₁ =>
    rw [found] at coin
    obtain ⟨s, coin, -⟩ := coin
    have coinShown := coin.object
    have value := coin.value
    have unspent := coin.unspent
    clear coin missing
    obtain ⟨⟨shown, fixed⟩, s, first, last, room, rows⟩ := (site.object.frozen now.same).inputs
    have begin_ := site.object.inputs.header.first now.same 8 (by decide)
    obtain rfl : s = b := by rw [← first, begin_, start]
    rv_run code' 150
    refine leads_branch (fun yes => absurd yes unspent) fun _ => ?_
    rv_run code' 124 250
    rw [add_sub_cancel_word, count_rows (k := 13) (i := 5675921253449092805)
      (n := tx.body.inputs.val.length) (by decide) (by omega),
      show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add ..).symm,
      sext_word (by omega), up_down (by omega), toNat_small (by omega), toNat_small (by omega)]
    have held : FirstHeld utxos tx (i + 1) := fun j small lt' => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp small with small | rfl
      · exact held j small lt'
      · rw [found]
        rfl
    by_cases more : i + 1 < tx.body.inputs.val.length
    · rw [ite_eq_right (by omega)]
      refine .done (.inr ⟨more, rfl, ?_, by rv_fact, by rv_fact, held, saved, F'', ?_⟩)
      · constructor
        case kept => dsimp only; rv_keeps
        all_goals rv_fact
      · rw [Nat.succ_mul]
        exact now
    · rw [ite_eq_left (by omega)]
      rv_run code' 152
      rw [all_held plain (by rwa [show tx.body.inputs.val.length = i + 1 by omega])]
      exact (haveEnd (all := true) site.link stack saved now most (by rv_fact) (by rv_fact)
        (by rv_fact; rfl) (by rv_keeps)).mono fun _ => .inl

end BtcLean.Impl.ISA.RV64.Chain
