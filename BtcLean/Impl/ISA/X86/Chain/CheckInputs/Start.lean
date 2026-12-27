import BtcLean.Impl.ISA.X86.Chain.CheckInputs.Regs
import BtcLean.Impl.ISA.X86.Chain.Coins.HaveInputs

/-!
# The start of `CheckTxInputs` on x86-64

Checked claims:

* `feeStart`: the function asks whether the inputs have coins, and goes to the first
  rejection or to the loop.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Watching changes_frozen taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {r : Nat → Word} {f : Flags} {tx : Tx} {utxos : UtxoSet} {F : List (Word × Nat)}
  {height : Nat} {m : Memory}

/-- The registers and the slot with the height after the call of `HaveInputs`. -/
def FeeEntry (r u : Nat → Word) (height : Nat) (heap : Memory) : Prop :=
  u 3 = r 6 ∧ u 14 = r 7 ∧ readLE heap (r 4 - 744#64) 4 = BitVec.ofNat 64 height

set_option maxRecDepth 65536 in
/-- The function asks whether the inputs have coins. -/
theorem feeStart (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image m)
    (coins : Linked p CoreCoinsAMD64.image m) (fetch : FetchesCoins V lib fs m)
    (site : FeeSite V r tx utxos height F m) :
    Leads p lib ⟨coreAMD64CheckTxInputsBase, r, f, m, fs⟩ fun t =>
      FeeAt V fs r utxos F m 624#64 (tx.body.inputs.val.length * V.cost)
        (fun u _ _ => u 3 = r 6) t ∧ (tx.inputCoins? utxos).isSome = false ∨
      FeeAt V fs r utxos F m 77#64 (tx.body.inputs.val.length * V.cost)
        (fun u _ heap => FeeEntry r u height heap ∧ u 0 = 1#64) t ∧
        (tx.inputCoins? utxos).isSome = true := by
  have ⟨link, df, stack, top, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .checkTxInputs
  have wide : ((r 1).setWidth 32).setWidth 64 = BitVec.ofNat 64 height := by
    have high := site.high
    rw [site.tall]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  replace fetch : ∀ {mid}, Frozen (user p) m mid → FetchesCoins V lib fs mid := fetch.frozen
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 768#64, 768)] m mid ∧
    FeeSaved p fs r m mid ∧ readLE mid (r 4 - 768#64) 8 = 4646213#64 ∧
      readLE mid (r 4 - 744#64) 4 = ((r 1).setWidth 32).setWidth 64)
        ⟨by region, ?_, by x_fact, ?_⟩ ?_
  rotate_left
  · x_fact
    rw [BitVec.ushiftRight_zero, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide),
      BitVec.setWidth_eq]
  rotate_left
  · constructor <;> x_fact
  rintro mid ⟨stores, saved, ret, tall⟩
  rw [wide] at tall
  have part : Part (r 4 - 768#64, 768) (r 4 - 66344#64, 66344) := by region
  have most : Part (r 4 - 66344#64, 66344) (r 4 - 66344#64, 66352) := by region
  have still := changes_frozen (p := user p) stores (by simpa using by region)
  have now := Watching.start (Q := (r 4 - 768#64, 768)) (S := (r 4 - 66344#64, 66344))
    (taken_part site.taken most) (fun f mem => (site.off f mem).mono_right most) site.view stores
      still part
  clear stores code'
  have below : r 4 - 768#64 - 65576#64 = r 4 - 66344#64 := by rw [BitVec.sub_sub]; rfl
  have low : Part (r 4 - 66344#64, 65584) (r 4 - 66344#64, 66344) := by region
  have inside : Part (r 4 - 66344#64, 65576) (r 4 - 66344#64, 66344) := by region
  refine leads_handed (leads_haveInputs (tx := tx) (utxos := utxos) (F := F) host saved.coins
    (fetch still) ?_) keep ?_
  · constructor
    case link =>
      simp only [↓readPut]
      rw [show r 4 + 18446744073709550848#64 = r 4 - 768#64 by bv_omega, ret]
      x_side
    case df => x_fact
    case count => exact site.count
    all_goals simp only [↓readPut]
    case object => exact site.object.frozen still
    case view => exact now.view
    case room => exact now.room site.room (by omega)
    all_goals rw [show r 4 + 18446744073709550848#64 = r 4 - 768#64 by bv_omega]
    case stack => rw [below]; region
    case top => region
    case taken => rw [below]; exact taken_part now.mine low
    case off => rw [below]; exact fun f mem => (now.away f mem).mono_right low
  rintro q g out q4 kept df' - ⟨q0, step, F', grown, view⟩ same
  simp only [↓readPut] at q4 step view ⊢
  rw [show r 4 + 18446744073709550848#64 = r 4 - 768#64 by bv_omega] at q4 step ⊢
  rw [below] at step
  rw [ret]
  have copy := FeeSaved.copy site now step (by simpa using by region)
  have regs : FeeRegs r q := by constructor <;> x_fact
  have q3 : q 3 = r 6 := by x_fact
  have q14 : q 14 = r 7 := by x_fact
  replace tall : readLE out (r 4 - 744#64) 4 = BitVec.ofNat 64 height := by x_fact
  replace saved := saved.copied host same copy
  have code' := saved.code .checkTxInputs
  replace now := now.access step same grown view (by simpa using inside)
  clear step copy grown view same still
  cases all : (tx.inputCoins? utxos).isSome with
  | false =>
    rw [all] at q0
    replace q0 : q 0 = 0#64 := q0
    x_run code'
    exact .done (.inl ⟨⟨rfl, rfl, regs, saved, F', q3, now.less (Nat.zero_add _).le⟩, rfl⟩)
  | true =>
    rw [all] at q0
    replace q0 : q 0 = 1#64 := q0
    x_run code'
    exact .done (.inr ⟨⟨rfl, rfl, regs, saved, F', ⟨⟨q3, q14, tall⟩, q0⟩,
      now.less (Nat.zero_add _).le⟩, rfl⟩)

end BtcLean.Impl.ISA.X86.Chain
