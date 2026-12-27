import BtcLean.Impl.ISA.X86.Chain.CheckInputs.Fault
import BtcLean.Impl.ISA.X86.Chain.CheckInputs.Loop
import BtcLean.Impl.ISA.X86.Chain.ValueOut

/-!
# The fee in `CheckTxInputs` on x86-64

Checked claims:

* `feePay`: the function rejects a transaction whose outputs have more value than its inputs.
  Otherwise it stores the difference.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FirstMature Since Spread Through Watching changes_frozen
  firstValue taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {r : Nat → Word} {f : Flags} {tx : Tx} {utxos : UtxoSet} {F : List (Word × Nat)}
  {height : Nat} {m : Memory}

/-- What the function returns for a good transaction: true and the fee. -/
def FeePaid (V : CoinView p H) (r : Nat → Word) (f : Flags) (fs : Word) (utxos : UtxoSet)
    (F : List (Word × Nat)) (cost fee : Nat) (m : Memory) : State → Prop :=
  Handed H ⟨coreAMD64CheckTxInputsBase, r, f, m, fs⟩ (F ++ [(r 4 - 66344#64, 66344), (r 8, 8)])
    fun q heap => q 0 = 1#64 ∧ readLE heap (r 8) 8 = BitVec.ofNat 64 fee ∧
      Through H (V.room (r 2)) F [(r 4 - 66344#64, 66344), (r 8, 8)] cost m heap ∧
      ∃ F', Spread H m F F' ∧ V.holds (r 2) utxos F' heap

set_option maxRecDepth 65536 in
/-- The function compares the amounts of the inputs and the outputs and stores the fee. -/
theorem feePay (host : Host p lib fs) (site : FeeSite V r tx utxos height F m) {t : State}
    (now : FeeSummed V fs r tx utxos height F m t) :
    Leads p lib t fun t =>
      (∃ fault, FeeRefused V fs r tx utxos height F m fault t) ∨
      FeePaid V r f fs utxos F (2 * (tx.body.inputs.val.length * V.cost))
        (firstValue utxos tx tx.body.inputs.val.length - tx.valueOut) m t ∧
        tx.valueOut ≤ firstValue utxos tx tx.body.inputs.val.length ∧
        firstValue utxos tx tx.body.inputs.val.length ≤ Consensus.maxMoney ∧
        FirstMature utxos tx height tx.body.inputs.val.length := by
  obtain ⟨_, u, g, heap, seg⟩ := t
  obtain ⟨at_, tls, regs, saved, F', ⟨u1, u3, u14, u15, low, mature⟩, now⟩ := now
  dsimp only at at_ tls regs saved u1 u3 u14 u15 now
  subst at_
  obtain rfl := tls.symm
  have max : Consensus.maxMoney = 2100000000000000 := by decide
  have ⟨link, _, stack, top, _, _, _, _, _, _, _, _, outputs, _, _, _, _, _⟩ := site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨u4, u12, df⟩ := regs
  have code' := saved.code .checkTxInputs
  obtain ⟨back, s15, s14, s13, s12, s5, s3, sg, fee, code, coins⟩ := saved
  x_run code'
  have place : Part (r 4 - 768#64, 32) (r 4 - 66344#64, 66344) := by region
  refine leads_pause (known := fun mid => Changes [(r 4 - 768#64, 32)] heap mid ∧
    readLE mid (r 4 - 768#64) 8 = 4647896#64 ∧ readLE mid (r 4 - 744#64) 1 = 1#64 ∧
      FeeSaved p fs r m mid) ⟨by region, by x_fact, ?_, ?_⟩ ?_
  · x_fact
    rfl
  · constructor <;> x_fact
  rintro mid ⟨stores, ret, flag, saved⟩
  have still := changes_frozen (p := user p) stores (by simpa using by region)
  replace now := (now.beside (Since.changes (H := H) stores
    (by simpa using taken_part now.mine place)) still (by simpa using place)).less
      (Nat.add_zero _).le
  clear stores still code' place regs back s15 s14 s13 s12 s5 s3 sg fee code coins
  have object := site.object.frozen now.same
  have code := saved.code
  x_call (leads_valueOut (tx := tx) host code) with q out changes result
  rename_i kept _ _
  rw [show r 4 + 18446744073709550712#64 = r 4 - 904#64 by bv_omega] at changes
  have part : Part (r 4 - 904#64, 136) (r 4 - 66344#64, 66344) := by region
  have still := changes_frozen (p := user p) changes (by simpa using by region)
  have step := Since.changes (H := H) changes (by simpa using taken_part now.mine part)
  have copy : Copy mid out (r 4 - 760#64) (r 4 - 760#64) 768 := step.copy (taken_part
    (now.step.owned site.taken site.off) (by region)) (by simpa using by region)
  replace saved := saved.copied host still copy
  replace flag : readLE out (r 4 - 744#64) 1 = 1#64 := by x_fact
  replace now := (now.beside step still (by simpa using part)).less (Nat.add_zero _).le
  have regs : FeeRegs r q := by constructor <;> x_fact
  have q3 : q 3 = r 6 := by x_fact
  have q15 : q 15 = BitVec.ofNat 64 (firstValue utxos tx tx.body.inputs.val.length) := by x_fact
  clear changes step copy still part object code u1 u3 u4 u12 u14 u15 df ret kept
  have ⟨u4, u12, df⟩ := regs
  have code' := saved.code .checkTxInputs
  x_run code' 2920
  rw [toInt_small (by omega), toInt_small (by omega)]
  refine leads_branch (fun under => ?_) fun cover => ?_
  · refine .done (.inl ⟨.below, ⟨rfl, rfl, ?_, saved, F', ?_, now⟩, by
      change _ < _
      omega⟩)
    · constructor <;> x_fact
    · change _ = _
      x_fact
  obtain ⟨fee, total⟩ := Nat.exists_eq_add_of_le
    (show tx.valueOut ≤ firstValue utxos tx tx.body.inputs.val.length by omega)
  have less : BitVec.ofNat 64 (firstValue utxos tx tx.body.inputs.val.length) -
      BitVec.ofNat 64 tx.valueOut = BitVec.ofNat 64 fee := by
    rw [total, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  x_run code'
  rw [less, toInt_small (by omega)]
  refine leads_branch (fun high => absurd high (by omega)) fun _ => ?_
  have ⟨back, s15, s14, s13, s12, s5, s3, sg, feeAt, code, coins⟩ := saved
  have ⟨feeShown, _⟩ := site.fee
  have gap : Apart (r 4 - 760#64, 768) (r 8, 8) := site.feeGap.mono (by region)
  have mine : H.Owned out (r 8) 8 := now.step.owned site.feeTaken site.feeOff
  have away : ∀ f ∈ F', Apart f (r 8, 8) :=
    now.grown.apart (a := r 8) (n := 8) site.feeTaken site.feeOff
  replace now := fun _ : Unit => now
  x_run code' 578
  refine leads_pause (known := fun fin => Changes [(r 8, 8)] out fin ∧ FeeSaved p fs r m fin ∧
    readLE fin (r 8) 8 = BitVec.ofNat 64 fee) ⟨by region, ?_, by x_fact⟩ ?_
  · constructor <;> x_fact
  rintro fin ⟨stores, saved, paid⟩
  have still := changes_frozen (p := user p) stores (by simpa using by region)
  have step := Since.changes (H := H) stores (by simpa using mine)
  have clear : ∀ q ∈ [] ++ [(r 8, 8)], ∀ f ∈ F', Apart q f := by
    simpa using fun a n mem => (away (a, n) mem).symm
  have all : Through H (V.room (r 2)) F [(r 4 - 66344#64, 66344), (r 8, 8)]
      (2 * (tx.body.inputs.val.length * V.cost)) m fin :=
    ((now ()).step.parts (T := [(r 4 - 66344#64, 66344), (r 8, 8)]) (by
      simpa using .inl .refl)).join (d := 0) (step.beside
        (V.room_after (now ()).view step still (by simp) clear)) (now ()).grown
        fun q mem => .inl ⟨q, by simp [List.mem_singleton.mp mem], .refl⟩
  have view := V.after (now ()).view step still (by simp) clear
  have grown := (now ()).grown
  clear stores still step now clear back s15 s14 s13 s12 s5 s3 sg feeAt code coins code'
  replace all := fun _ : Unit => all
  replace view := fun _ : Unit => view
  have ⟨back, s15, s14, s13, s12, s5, s3, sg, _, _, _⟩ := saved
  have code' := saved.code .checkTxInputs
  x_run code'
  x_run code'
  rw [total, Nat.add_sub_cancel_left]
  refine (handed_back (H := H) (f := f) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
    (all ()).keeps ⟨by x_fact, by x_fact, all (), F', grown, view ()⟩).mono fun _ done =>
      .inr ⟨done, Nat.le_add_right _ _, total ▸ low, mature⟩

end BtcLean.Impl.ISA.X86.Chain
