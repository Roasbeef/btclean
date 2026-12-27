import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Start
import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.Hash
import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.TotalStart

/-!
# The script hash count inside `GetTransactionSigOpCost`

Checked claims:

* `totalHash`: the function adds four times the script hash count when the flag
  for script hashes is set.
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
  {F F' : List (Word × Nat)} {i n spent cost : Nat} {m heap : Memory} {flags : Flags}

/-- The count in front of the inputs. -/
def fixedCost (flags : Flags) (coins : List Coin) (tx : Tx) : Nat :=
  4 * tx.legacySigOpCount + if flags.p2sh then 4 * tx.payToScriptHashSigOpCount coins else 0

set_option maxRecDepth 65536 in
/-- The function adds the count of the script hash inputs when the rule is active. -/
theorem totalHash (cover : lib.Covers (heapLibrary H)) (access : AccessesCoins V lib m)
    (total : TotalSite V lib r flags tx utxos coins F m) (start : readLE m (r 10) 8 = b) {t : State}
    (now : TotalAt V lib cell r b tx utxos F m 74#64 (4 * tx.legacySigOpCount) 0 t) :
    Leads p lib t (TotalAt V lib cell r b tx utxos F m 80#64 (fixedCost flags coins tx)
      (tx.sumOverInputs (hashRoom V) coins)) := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, regs, u11, u12, F', now⟩ := now
  dsimp only at at_ regs u11 u12 now
  subst at_
  have site := total.site
  have stack := site.stack
  have code' := now.saved.code .getTransactionSigOpCost
  obtain ⟨u2, u8, u9, u18, u22, u25, kept⟩ := id regs
  have bit := hash_bit flags
  rw [← total.mask] at bit
  rv_run code' 80
  rw [bit]
  by_cases on : flags.p2sh = true
  · rw [ite_eq_left on]
    refine leads_branch (fun no => absurd no (by decide)) fun _ => ?_
    rv_run code'
    refine name_regs fun w regs' => ?_
    have w1 : w 1 = coreRV64GetTransactionSigOpCostBase + 232#64 := by subst regs'; rfl
    have w2 : w 2 = r 2 - 112#64 := by subst regs'; rv_fact
    have w10 : w 10 = r 10 := by subst regs'; rv_fact
    have w11 : w 11 = r 11 := by subst regs'; rv_fact
    have wregs : TotalRegs cell (4 * tx.legacySigOpCount) r w := by
      subst regs'
      constructor
      case kept => rv_keeps
      all_goals rv_fact
    clear regs'
    have below : w 2 - 65648#64 = r 2 - 65760#64 := by rw [w2, BitVec.sub_sub]; rfl
    have low : Part (r 2 - 65760#64, 65648) (r 2 - 65760#64, 65760) := by region
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id now.saved.host
    refine leads_handed (leads_getP2SHSigOpCount (tx := tx) (utxos := utxos) (coins := coins)
      (F := F') now.saved.host now.saved.code now.saved.callees cover (access.frozen now.same)
      ⟨by rw [w1]; decide, by rw [below]; region, by rw [below]; exact taken_part now.mine low,
        by rw [below]; exact fun f mem => (now.away f mem).mono_right low,
        by rw [w10]; exact site.object.frozen now.same, site.inverses.frozen now.same,
        by rw [w11]; exact now.view, site.found, site.count, site.small⟩
      (by rw [w11]; exact now.room total.room (by unfold totalRoom; omega))) keep ?_
    rintro x fin x2 kept' - ⟨x10, step, F'', grown, view⟩ still
    rw [w1]
    rw [below, w11] at step
    replace now := (now.access step still grown (w11 ▸ view) (by simpa using
      ⟨low, by region⟩)).less (k := tx.sumOverInputs (hashRoom V) coins) (by omega)
    obtain ⟨-, u8, u9, u18, u22, u25, kept⟩ := id wregs
    replace x2 : x 2 = r 2 - 112#64 := x2.trans w2
    obtain ⟨⟨shown, fixed⟩, s, first, last, room, rows⟩ := (site.object.frozen now.same).inputs
    obtain rfl : s = b := by
      rw [← first, site.object.inputs.header.first now.same 8 (by decide), start]
    have kept : Keeps [3, 4, 26, 27] x r := fun k mem =>
      (kept' k (by revert k; decide)).trans (kept k mem)
    have x8 : x 8 = BitVec.ofNat 64 (4 * tx.legacySigOpCount) := by rv_fact
    have x9 : x 9 = r 12 := by rv_fact
    have x18 : x 18 = r 11 := by rv_fact
    have x22 : x 22 = cell := by rv_fact
    have x25 : x 25 = r 10 := by rv_fact
    clear u8 u9 u18 u22 u25 kept' wregs step view grown w1 w2 w10 w11
    have code' := now.saved.code .getTransactionSigOpCost
    rv_run code' 80
    refine .done ⟨rfl, ?_, by rv_fact, by rv_fact, F'', now⟩
    rw [fixedCost, ite_eq_left on]
    constructor
    case kept => dsimp only; rv_keeps
    case u8 =>
      rw [BitVec.ofNat_add, ← four_counts total.hash]
      rv_fact
    all_goals rv_fact
  · rw [ite_eq_right on]
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    rw [fixedCost, ite_eq_right on, Nat.add_zero]
    refine .done ⟨rfl, ?_, by rv_fact, by rv_fact, F', now.less (Nat.zero_le _)⟩
    constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
