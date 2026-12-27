import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.TotalHash
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Start
import BtcLean.Impl.ISA.X86.Chain.SigOpCost.Hash
import BtcLean.Impl.ISA.X86.Chain.SigOpCost.TotalStart

/-!
# The script hash count inside `GetTransactionSigOpCost` on x86-64

Checked claims:

* `hash_byte`: the script hash bit of the flags in a register of 8 bits.
* `hash_site`: the arguments of `GetP2SHSigOpCount`.
* `totalHash`: the function adds four times the script hash count when the flag
  for script hashes is set.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since changes_frozen fixedCost flagArgument hashRoom taken_part
  totalRoom)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs b : Word} {r : Nat → Word} {flags : Script.Flags} {tx : Tx} {utxos : UtxoSet}
  {coins : List Coin} {F : List (Word × Nat)} {m : Memory}

/-- The script hash bit of the flags in the lowest byte. -/
theorem hash_byte (f : Script.Flags) : (flagArgument f).setWidth 8 &&& 1#8 =
    if f.p2sh then 1#8 else 0 := by
  unfold flagArgument Spend.coreFlagWord
  rcases f with ⟨a, b, c, d, e, f, g⟩
  revert a b c d e f g
  decide +kernel

/-- The arguments of the count for the script hash inputs. -/
theorem hash_site {w : Nat → Word} {x : Word} {spent : Nat} {F' : List (Word × Nat)}
    {heap : Memory} (site : CostSite V r 65736 tx utxos coins F m)
    (now : Viewing V fs r 65736 (r 6) utxos F m spent F' heap)
    (ret : readLE heap (r 4 - 96#64) 8 = x) (link : Canonical x) (df : Forward w)
    (w4 : w 4 = r 4 - 96#64) (w7 : w 7 = r 7) (w6 : w 6 = r 6) :
    CostSite V w 65640 tx utxos coins F' heap := by
  have stack := site.stack
  have below : r 4 - 96#64 - 65640#64 = r 4 - 65736#64 := by rw [BitVec.sub_sub]; rfl
  have low : Part (r 4 - 65736#64, 65648) (r 4 - 65736#64, 65736) := by region
  constructor
  case link => rwa [w4, ret]
  case df => exact df
  case stack => rw [w4, below]; region
  case top => rw [w4]; region
  case taken => rw [w4, below]; exact taken_part now.mine low
  case off => rw [w4, below]; exact fun f mem => (now.away f mem).mono_right low
  case object => rw [w7]; exact site.object.frozen now.same
  case view => rw [w6]; exact now.view
  case found => exact site.found
  case count => exact site.count
  case small => exact site.small

set_option maxRecDepth 65536 in
/-- The function adds the count of the script hash inputs when the rule is active. -/
theorem totalHash (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (access : AccessesCoins V lib fs m) (total : TotalSite V r flags tx utxos coins F m)
    (start : readLE m (r 7) 8 = b) {t : State}
    (now : TotalAt V fs r b tx utxos F m 81#64 (4 * tx.legacySigOpCount) 0 t) :
    Leads p lib t (TotalAt V fs r b tx utxos F m 91#64 (fixedCost flags coins tx)
      (tx.sumOverInputs (hashRoom V) coins)) := by
  obtain ⟨_, u, g, heap, seg⟩ := t
  obtain ⟨at_, tls, regs, u2, u6, slot, F', now⟩ := now
  dsimp only at at_ tls regs u2 u6 slot now
  subst at_
  obtain rfl := tls.symm
  have site := total.site
  have stack := site.stack
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨u4, u12, u13, u14, df⟩ := regs
  have bit := hash_byte flags
  have mask := congrArg (BitVec.setWidth 8) total.mask
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide)]
    at mask
  rw [← mask] at bit
  have code' := now.saved.code .getTransactionSigOpCost
  x_run code' 91 248
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide),
    bit]
  by_cases on : flags.p2sh = true
  · rw [ite_eq_left on]
    refine leads_branch (fun no => absurd no (by decide)) fun _ => ?_
    x_run code'
    refine leads_pause (known := fun mid => Changes [(r 4 - 96#64, 8)] heap mid ∧
      readLE mid (r 4 - 96#64) 8 = 4645989#64 ∧ readLE mid (r 4 - 80#64) 8 = r 6)
        ⟨by region, by x_fact, by x_fact⟩ ?_
    rintro mid ⟨stores, ret, slot⟩
    replace now := now.below host stack stores (by region) (by region)
    clear stores code'
    refine leads_handed (leads_getP2SHSigOpCount (tx := tx) (utxos := utxos) (coins := coins)
      (F := F') host now.saved.code now.saved.callees cover (access.frozen now.same)
      (hash_site site now ret (by x_side) (by x_fact) (by x_fact) (by x_fact) (by x_fact)) ?_)
        keep ?_
    · simp only [↓readPut]
      exact now.room total.room (by unfold totalRoom; omega)
    rintro w g out w4 kept df - ⟨w0, step, F'', grown, view⟩ still
    simp only [↓readPut] at w4 step view ⊢
    rw [show r 4 + 18446744073709551520#64 = r 4 - 96#64 by bv_omega] at step ⊢
    rw [show r 4 - 96#64 - 65640#64 = r 4 - 65736#64 by rw [BitVec.sub_sub]; rfl] at step
    rw [ret]
    have low : Part (r 4 - 65736#64, 65640) (r 4 - 65736#64, 65736) := by region
    have local_ : Part (r 4 - 80#64, 8) (r 4 - 65736#64, 65736) := by region
    have copy : Copy mid out (r 4 - 80#64) (r 4 - 80#64) 8 :=
      now.toWatching.copy step local_ (by simpa using by region)
    replace slot : readLE out (r 4 - 80#64) 8 = r 6 := by x_fact
    replace now := (now.access host step still grown view (by simpa using ⟨low, by region⟩)).less
      (k := tx.sumOverInputs (hashRoom V) coins) (by omega)
    have w4 : w 4 = r 4 - 88#64 := by x_fact
    have w12 : w 12 = BitVec.ofNat 64 (4 * tx.legacySigOpCount) := by x_fact
    have w13 : w 13 = ((r 2).setWidth 32).setWidth 64 := by x_fact
    have w14 : w 14 = r 7 := by x_fact
    clear kept copy step still view grown ret
    obtain ⟨header, s, first, last, -, -⟩ := (site.object.frozen now.same).inputs
    obtain rfl : s = b := by
      rw [← first, site.object.inputs.header.first now.same 8 (by decide), start]
    obtain ⟨shown, fixed⟩ := header.user
    have code' := now.saved.code .getTransactionSigOpCost
    x_run code' 91
    refine .done ⟨rfl, rfl, ?_, by x_fact, by x_fact, slot, F'', now⟩
    rw [fixedCost, ite_eq_left on]
    constructor
    case u12 =>
      rw [BitVec.ofNat_add, ← four_counts total.hash]
      x_fact
    all_goals x_fact
  · rw [ite_eq_right on]
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    rw [fixedCost, ite_eq_right on, Nat.add_zero]
    refine .done ⟨rfl, rfl, regs, u2, u6, slot, F', now.less (Nat.zero_le _)⟩

end BtcLean.Impl.ISA.X86.Chain
