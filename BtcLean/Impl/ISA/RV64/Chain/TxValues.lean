import BtcLean.Impl.ISA.RV64.Chain.TxRejected
import BtcLean.Impl.ISA.RV64.Chain.TxStart

/-!
  # The amounts in CheckTransaction in Core on RV64

  The function tests each amount and each partial sum against the maximum. In the
  consensus rules this is one test of the sum over the natural numbers.

  Checked claims:
  * `txAmounts`: the loop comes to a rejection exactly if the sum is above the maximum.
  * `txValued`: the same for the outputs of the transaction, with the frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {post : State → Prop} {acc : Nat}

/-- The registers that the loop over the amounts leaves alone. -/
abbrev txAmountKept : List Nat := [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- One round of the loop over the amounts. -/
def TxAmountDone (b last : Word) (acc : Nat) (x : TxOut) (u : Nat → Word) (heap : Memory)
    (t : State) : Prop :=
  t.mem = heap ∧ Keeps (13 :: txAmountKept) t.regs u ∧
  ((∃ c : TxFault, c.done = coreRV64CheckTransactionBase + 574#64 ∧ t.pc = c.base ∧
      Consensus.maxMoney < acc + x.value.toNat) ∨
    t.pc = (if last = b + 40#64 then coreRV64CheckTransactionBase + 776#64
      else coreRV64CheckTransactionBase + 318#64) ∧
    acc + x.value.toNat ≤ Consensus.maxMoney ∧
    t.regs 12 = b + 40#64 ∧ t.regs 14 = BitVec.ofNat 64 (acc + x.value.toNat))

set_option maxRecDepth 65536 in
/-- One round of the loop over the amounts. -/
theorem txAmount {x : TxOut} {last : Word}
    (code : Linked p CoreBlockRV64.image heap) (row : OutputAt p b x heap)
    (u12 : u 12 = b) (u13 : u 13 = BitVec.ofNat 64 Consensus.maxMoney)
    (u14 : u 14 = BitVec.ofNat 64 acc) (u21 : u 21 = last) (range : acc ≤ Consensus.maxMoney) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 318#64, u, heap⟩
      (TxAmountDone b last acc x u heap) := by
  have max : Consensus.maxMoney = 2100000000000000 := by decide
  obtain ⟨⟨shown, fixed⟩, value, _⟩ := row
  have amount : x.value.toBitVec = BitVec.ofNat 64 x.value.toNat := by simp
  have wide := x.value.toNat_lt
  rw [amount] at value
  have code' := code .checkTransaction
  rv_run code' 300 324
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have half : x.value.toNat < 2 ^ 63 := by
      rw [BitVec.toInt_eq_toNat_cond, toNat_small wide] at yes
      split at yes <;> omega
    clear yes
    rv_run code' 952
    rw [toInt_small (by omega), toInt_small (by omega)]
    refine leads_branch (fun more => ?_) fun less => ?_
    · refine .done ⟨rfl, by clear u13 u21; rv_keeps, .inl ⟨.large, rfl, rfl, by omega⟩⟩
    rv_run code' 1034
    rw [← BitVec.ofNat_add, toInt_small (by omega), toInt_small (by omega)]
    refine leads_branch (fun more => ?_) fun less => ?_
    · refine .done ⟨rfl, by clear u13 u21; rv_keeps, .inl ⟨.total, rfl, rfl, by omega⟩⟩
    rv_run code' 776 318
    refine .done ⟨rfl, by clear u13 u21; rv_keeps, .inr ⟨?_, by omega, by rv_fact, by rv_fact⟩⟩
    rfl
  · refine .done ⟨rfl, by clear u13 u21; rv_keeps, .inl ⟨.negative, rfl, rfl, ?_⟩⟩
    rw [BitVec.toInt_eq_toNat_cond, toNat_small wide] at no
    split at no <;> omega

/-- The loop over the amounts. -/
theorem txAmounts {x : TxOut} {xs : List TxOut} {last : Word}
    (code : Linked p CoreBlockRV64.image heap) (rows : Rows p (OutputAt p) 40 b (x :: xs) heap)
    (room : b.toNat + 40 * (x :: xs).length < 2 ^ 63)
    (u12 : u 12 = b) (u13 : u 13 = BitVec.ofNat 64 Consensus.maxMoney)
    (u14 : u 14 = BitVec.ofNat 64 acc) (u21 : u 21 = last) (range : acc ≤ Consensus.maxMoney)
    (end_ : last = b + BitVec.ofNat 64 (40 * (x :: xs).length)) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 318#64, u, heap⟩ fun t =>
      t.mem = heap ∧ Keeps txAmountKept t.regs u ∧
        ((∃ c : TxFault, c.done = coreRV64CheckTransactionBase + 574#64 ∧ t.pc = c.base ∧
            ¬acc + outputSum (x :: xs) ≤ Consensus.maxMoney) ∨
          t.pc = coreRV64CheckTransactionBase + 776#64 ∧
            acc + outputSum (x :: xs) ≤ Consensus.maxMoney) := by
  have total (xs : List TxOut) (x : TxOut) (acc : Nat) :
      acc + outputSum (x :: xs) = acc + x.value.toNat + outputSum xs := by
    simp only [outputSum, List.map_cons, List.sum_cons, Nat.add_assoc]
  induction xs generalizing x b acc u with
  | nil =>
    refine (txAmount code rows.1 u12 u13 u14 u21 range).mono ?_
    rintro t ⟨same, keeps, h⟩
    refine ⟨same, fun n mem => keeps n (.tail _ mem), ?_⟩
    rw [total, show outputSum [] = 0 from rfl, Nat.add_zero]
    rcases h with ⟨c, late, pc, more⟩ | ⟨pc, less, _⟩
    · exact .inl ⟨c, late, pc, by omega⟩
    · rw [ite_eq_left (show last = b + 40#64 from end_)] at pc
      exact .inr ⟨pc, less⟩
  | cons y xs ih =>
    refine (txAmount code rows.1 u12 u13 u14 u21 range).bind ?_
    rintro ⟨_, q, _⟩ ⟨same, keeps, h⟩
    dsimp only at same keeps h
    subst same
    rw [total]
    rcases h with ⟨c, late, pc, more⟩ | ⟨pc, less, q12, q14⟩
    · exact .done ⟨rfl, fun n mem => keeps n (.tail _ mem), .inl ⟨c, late, pc, by omega⟩⟩
    rw [ite_eq_right fun eq => more_rows (by decide) room (end_.symm.trans eq)] at pc
    subst pc
    refine (ih rows.2 (next_room room) q12 (by rv_fact) q14 (by rv_fact) less
      (end_.trans ?_)).mono ?_
    · rw [BitVec.add_assoc]
      exact next_rows
    · rintro t ⟨same, kept, h⟩
      exact ⟨same, keeps_after kept fun n mem => keeps n (.tail _ mem), h⟩

set_option maxRecDepth 65536 in
/-- The test of the amounts. -/
theorem txValued (site : TxSite p H tx r m) (stage : TxStage p lib H cell 0 r m u heap)
    (ends : TxEnds r m u) (some : tx.body.outputs.val ≠ []) (u12 : u 12 = u 20)
    (u14 : u 14 = 0#64)
    (fault : ∀ (c : TxFault) u, c.done = coreRV64CheckTransactionBase + 574#64 →
      TxStage p lib H cell 0 r m u heap →
      ¬tx.TotalOutputValueLeMaxMoney → Leads p lib ⟨c.base, u, heap⟩ post)
    (next : ∀ u, TxStage p lib H cell 0 r m u heap → TxEnds r m u →
      tx.TotalOutputValueLeMaxMoney →
      Leads p lib ⟨coreRV64CheckTransactionBase + 776#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 290#64, u, heap⟩ post := by
  obtain ⟨_, start, first, last, room, rows⟩ := site.object.outputs
  simp only [BitVec.add_assoc, addLiterals] at last
  obtain ⟨moneyShown, moneyFixed, money⟩ := site.money.read
  have goal : tx.TotalOutputValueLeMaxMoney ↔
      0 + outputSum tx.body.outputs.val ≤ Consensus.maxMoney := by
    rw [Nat.zero_add]
    rfl
  rw [goal] at fault next
  clear goal
  generalize tx.body.outputs.val = xs at *
  obtain ⟨saved, ⟨u2, u18, u19, kept⟩, later, step⟩ := stage
  obtain ⟨u9, u22, u8, u20, u21⟩ := ends
  have code := saved.code
  have code' := code .checkTransaction
  have money' : readLE heap 9417800#64 8 = BitVec.ofNat 64 Consensus.maxMoney := by
    have := fixed_copy later moneyFixed
    rv_fact
  rv_run code' 318
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil some
  refine (txAmounts (b := start) (acc := 0) code (rows.frozen later) room (by rv_fact) (by rv_fact)
    (by rv_fact) (by rv_fact) (Nat.zero_le _) rfl).bind ?_
  rintro ⟨_, w, out⟩ ⟨same, keeps, h⟩
  dsimp only at same keeps h
  subst same
  have regs : TxRegs cell r w := by
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  have ends : TxEnds r m w := by constructor <;> rv_fact
  rcases h with ⟨c, late, rfl, more⟩ | ⟨rfl, less⟩
  · exact fault c _ late ⟨saved, regs, later, step⟩ more
  · exact next _ ⟨saved, regs, later, step⟩ ends less

end BtcLean.Impl.ISA.RV64.Chain
