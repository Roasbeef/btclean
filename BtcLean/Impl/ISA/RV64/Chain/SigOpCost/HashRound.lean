import BtcLean.Impl.ISA.RV64.Chain.Coins.AccessCoin
import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.HashNext

/-!
# One input in `GetP2SHSigOpCount`

The function looks up the coin of the input. When the script of the coin is a
script hash, it adds the count of the script that the input carries.

Checked claims:

* `hashRound`: the loop returns the count, or it goes on with the next input.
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

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem hashRound (cover : lib.Covers (heapLibrary H)) (access : AccessesCoins V lib m)
    (site : CostSite V r (r 2 - 65648#64, 65648) tx utxos coins F m) (plain : ¬tx.Coinbase)
    (lt : i < tx.body.inputs.val.length) (start : readLE m (r 10) 8 = b)
    (room : ∃ k, V.room (r 11) m (k + tx.sumOverInputs (hashRoom V) coins)) {t : State}
    (now : HashLoop V lib cell r b tx utxos coins F m i t) :
    Leads p lib t fun t =>
      HashBack V r utxos F (tx.sumOverInputs (hashRoom V) coins)
        (tx.sumOverInputs hashTerm coins) m t ∨
      i + 1 < tx.body.inputs.val.length ∧ HashLoop V lib cell r b tx utxos coins F m (i + 1) t := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, regs, u13, u14, F', now⟩ := now
  dsimp only at at_ regs u13 u14 now
  subst at_
  obtain ⟨coin, coinAt, lookup⟩ := found_coin site.found plain lt
  have stack := site.stack
  have few := sumFirst_room (f := hashRoom V) lt coinAt
  have rows : Rows p (InputAt p) 104 b tx.body.inputs.val heap := by
    obtain ⟨-, s, first, -, -, rows⟩ := (site.object.frozen now.same).inputs
    have begin_ := site.object.inputs.header.first now.same 8 (by decide)
    rwa [show s = b by rw [← first, begin_, start]] at rows
  have row := rows.at lt
  obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, u24, kept⟩ := id regs
  have code' := now.saved.code .getP2SHSigOpCount
  rv_run code'
  rw [BitVec.mul_comm, ← BitVec.ofNat_mul]
  have fixed := row.record.fixed
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id now.saved.host
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64GetP2SHSigOpCountBase + 124#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 112#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 11 := by subst regs'; rv_fact
  have w11 : w 11 = b + BitVec.ofNat 64 (104 * i) := by subst regs'; rv_fact
  have w25 : w 25 = BitVec.ofNat 64 (104 * i) := by subst regs'; rv_fact
  have w8 : w 8 = r 10 := by subst regs'; rv_fact
  have wregs : HashRegs cell b i (sumFirst hashTerm coins tx i) r w := by
    subst regs'
    constructor <;> rv_fact
  clear regs' u13 u14
  have below : w 2 - 65536#64 = r 2 - 65648#64 := by rw [w2, BitVec.sub_sub]; rfl
  have low : Part (r 2 - 65648#64, 65536) (r 2 - 65648#64, 65648) := by region
  refine leads_access access now.same (now.site (o := tx.body.inputs.val[i].prevout)
    (stack := by rw [below]; region) (part := by rw [below]; exact low)
    (link := by rw [w1]; decide) (w10 := w10) (point := by rw [w11]; exact row.point)
    (fixed := by rw [w11]; exact fun x hit => fixed x (Part.head (by decide) x hit)) room (by
      have : V.cost ≤ hashRoom V tx.body.inputs.val[i].scriptSig.code.val coin
        (tx.inputWitness i) := Nat.le_add_right _ _
      omega)) keep ?_
  intro q out F'' q2 kept' still step grown view shown'
  rw [w1]
  rw [below, w10] at step
  rw [lookup] at shown'
  replace now := now.access step still grown (w10 ▸ view) (by simpa using ⟨low, by region⟩)
  obtain ⟨⟨g, inside, part'⟩, s, held, f, mem, part⟩ := id shown'
  obtain ⟨a, q10⟩ : ∃ a, q 10 = a := ⟨_, rfl⟩
  rw [q10] at held part'
  have regs : HashRegs cell b i (sumFirst hashTerm coins tx i) r q := by
    obtain ⟨w2, w8, w9, w18, w19, w20, w21, w22, w24, kept⟩ := wregs
    constructor
    case kept => exact fun k mem => (kept' k (by revert k; decide)).trans (kept k mem)
    all_goals rv_fact
  have q25 : q 25 = BitVec.ofNat 64 (104 * i) := by rv_fact
  clear kept' wregs w25 w8 w10 w11 w1 q2 grown view step shown' rows
  have row := row.frozen still
  have begin_ := (site.object.inputs.header.first now.same 8 (by decide)).trans start
  have headerAt := site.object.inputs.header.shown
  have headerFixed := site.object.inputs.header.fixed
  clear still
  have object := held.object
  have value := held.value
  have field : Part (a + 8#64, 32) (a, 48) := by region
  have away {x : Word} {k : Nat} (low : Part (x, k) (r 2 - 65648#64, 65648)) :
      Apart (x, k) (a + 8#64, 32) ∧
        Apart (x, k) (s, coin.output.scriptPubKey.code.val.length) :=
    ⟨((now.away g inside).mono_right low).symm.mono_right (field.trans part'), ((now.away f
      mem).mono_right low).symm.mono_right part⟩
  obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, u24, kept⟩ := id regs
  have code' := now.saved.code .getP2SHSigOpCount
  rv_run code'
  refine leads_branch (fun yes => absurd yes held.unspent) fun _ => ?_
  have host := now.saved.host
  have code := now.saved.code
  have seen : SeenAt p (r 2 - 112#64 - 32#64, 32)
      (a + 8#64) coin.output.scriptPubKey.code.val out :=
    held.script.seen (away (by region)).1 (away (by region)).2
  rv_run code'
  rv_call (leads_isPayToScriptHash (bytes := coin.output.scriptPubKey.code.val) host) with q' mid
    changes result
  have part₁ : Part (r 2 - 112#64 - 32#64, 32) (r 2 - 65648#64, 65648) := by region
  have still := changes_frozen (p := p) changes (by simpa using by region)
  have step := Since.changes (H := H) changes (by simpa using taken_part now.mine part₁)
  replace now := now.beside step still (by simpa using ⟨part₁, by region⟩)
  have script := held.script.after step (by simpa using (away part₁).1)
    (by simpa using (away part₁).2)
  replace regs : HashRegs cell b i (sumFirst hashTerm coins tx i) r q' := by
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  have q23 : q' 23 = a + 8#64 := by rv_fact
  have q25' : q' 25 = BitVec.ofNat 64 (104 * i) := by rv_fact
  clear changes step seen held value object
  have begin_ := (site.object.inputs.header.first now.same 8 (by decide)).trans start
  have code' := now.saved.code .getP2SHSigOpCount
  rv_run code' 82
  have total := sumFirst_next (f := hashTerm) lt coinAt
  have cost := sumFirst_next (f := hashRoom V) lt coinAt
  have unit : hashRoom V tx.body.inputs.val[i].scriptSig.code.val coin (tx.inputWitness i) =
    V.cost + 2 * tx.body.inputs.val[i].scriptSig.code.val.length := rfl
  have roomAt := (now.room (k := 2 * tx.body.inputs.val[i].scriptSig.code.val.length) room
    (by omega)).imp fun _ => V.room_heap
  by_cases hash : isPayToScriptHash coin.output.scriptPubKey.code.val = true
  · rw [ite_eq_left hash]
    refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
    rv_run code'
    refine name_regs fun w regs' => ?_
    have w1 : w 1 = coreRV64GetP2SHSigOpCountBase + 164#64 := by subst regs'; rfl
    have w2 : w 2 = r 2 - 112#64 := by subst regs'; rv_fact
    have w10 : w 10 = a + 8#64 := by subst regs'; rv_fact
    have w11 : w 11 = b + BitVec.ofNat 64 (104 * i) + 40#64 := by subst regs'; rv_fact
    have wregs : HashRegs cell b i (sumFirst hashTerm coins tx i) r w := by
      obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, u24, kept⟩ := regs
      subst regs'
      constructor <;> rv_fact
    clear regs'
    have below : w 2 - 4368#64 = r 2 - 4480#64 := by rw [w2, BitVec.sub_sub]; rfl
    have low : Part (r 2 - 4480#64, 4368) (r 2 - 65648#64, 65648) := by region
    refine leads_handed (leads_redeemSigOpCount (lock := coin.output.scriptPubKey.code.val)
      (sig := tx.body.inputs.val[i].scriptSig.code.val) now.saved.host now.saved.code
      now.saved.callees cover ⟨by rw [w1]; decide, by rw [below]; region,
        by rw [below]; exact taken_part now.mine low,
        by rw [below, w10]; exact script.seen (away low).1 (away low).2,
        by rw [w11]; exact row.script, site.small _ (List.getElem_mem lt), roomAt⟩)
      keep ?_
    rintro x fin x2 kept' - ⟨step, x10⟩ still
    rw [below] at step
    rw [w1]
    replace now := now.beside step still (by simpa using ⟨low, by region⟩)
    obtain ⟨w2, w8, w9, w18, w19, w20, w21, w22, w24, kept⟩ := wregs
    have code' := now.saved.code .getP2SHSigOpCount
    rv_run code' 82
    replace kept : Keeps [3, 4, 26, 27] x r := fun k mem =>
      (kept' k (by revert k; decide)).trans (kept k mem)
    have x8 : x 8 = r 10 := by rv_fact
    have x9 : x 9 = r 11 := by rv_fact
    have x18 : x 18 = 18446744073709551615#64 := by rv_fact
    have x19 : x 19 = 104#64 := by rv_fact
    have x20 : x 20 = 5675921253449092805#64 := by rv_fact
    have x22 : x 22 = cell := by rv_fact
    have x24 : x 24 = BitVec.ofNat 64 i := by rv_fact
    clear kept'
    refine hashNext site lt start ?_ (now.less (by omega))
    rw [total, hashTerm, inputPayToScriptHashSigOps, ite_eq_left hash, Nat.add_comm]
    constructor
    case u21 =>
      rv_fact
      exact add_counts _ _
    case kept => rv_keeps
    all_goals rv_fact
  · rw [ite_eq_right hash]
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    refine hashNext site lt start ?_ (now.less ?_)
    · rw [total, hashTerm, inputPayToScriptHashSigOps, ite_eq_right hash]
      exact regs
    · omega

end BtcLean.Impl.ISA.RV64.Chain
