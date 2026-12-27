import BtcLean.Impl.ISA.X86.Chain.TxRejected
import BtcLean.Impl.ISA.X86.Chain.TxStart

/-!
  # The amounts in CheckTransaction in Core on x86-64

  The function tests each amount and each partial sum against the maximum. In the
  consensus rules this is one test of the sum over the natural numbers.

  Checked claims:
  * `txAmounts`: the loop comes to a rejection exactly if the sum is above the maximum.
  * `txValued`: the same for the outputs of the transaction, with the frame.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (OutputAt Rows TxFault more_rows next_room next_rows outputSum)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {fs b : Word} {tx : Tx} {g : Flags} {post : State → Prop} {acc : Nat}

/-- One round of the loop over the amounts. -/
def TxAmountDone (b last fs : Word) (acc : Nat) (x : TxOut) (u : Nat → Word) (heap : Memory)
    (t : State) : Prop :=
  t.mem = heap ∧ t.fsBase = fs ∧ Keeps (1 :: txLoopKept) t.regs u ∧
  ((∃ c : TxFault, faultDone c = coreAMD64CheckTransactionBase + 1038#64 ∧ t.pc = faultBase c ∧
      Consensus.maxMoney < acc + x.value.toNat) ∨
    t.pc = (if last = b + 40#64 then coreAMD64CheckTransactionBase + 1240#64
      else coreAMD64CheckTransactionBase + 626#64) ∧
    acc + x.value.toNat ≤ Consensus.maxMoney ∧
    t.regs 6 = b + 40#64 ∧ t.regs 2 = BitVec.ofNat 64 (acc + x.value.toNat))

set_option maxRecDepth 65536 in
/-- One round of the loop over the amounts. -/
theorem txAmount {x : TxOut} {last : Word}
    (code : Linked p CoreBlockAMD64.image heap) (row : OutputAt (user p) b x heap)
    (u6 : u 6 = b) (u1 : u 1 = BitVec.ofNat 64 Consensus.maxMoney)
    (u2 : u 2 = BitVec.ofNat 64 acc) (u13 : u 13 = last) (range : acc ≤ Consensus.maxMoney) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 626#64, u, g, heap, fs⟩
      (TxAmountDone b last fs acc x u heap) := by
  have max : Consensus.maxMoney = 2100000000000000 := by decide
  obtain ⟨record, value, _⟩ := row
  obtain ⟨shown, fixed⟩ := record.user
  have amount : x.value.toBitVec = BitVec.ofNat 64 x.value.toNat := by simp
  have wide := x.value.toNat_lt
  rw [amount] at value
  have code' := code .checkTransaction
  x_run code' 592 634
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have half : x.value.toNat < 2 ^ 63 := by
      rw [BitVec.toInt_eq_toNat_cond, toNat_small wide] at yes
      split at yes <;> omega
    clear yes
    x_run code' 601 1537
    rw [toInt_small (by omega), toInt_small (by omega)]
    refine leads_branch (fun more => ?_) fun less => ?_
    · exact .done ⟨rfl, rfl, by clear u13 u1; x_keeps, .inl ⟨.large, rfl, rfl, by omega⟩⟩
    x_run code' 613 1700
    rw [← BitVec.ofNat_add, toInt_small (by omega), toInt_small (by omega)]
    refine leads_branch (fun more => ?_) fun less => ?_
    · exact .done ⟨rfl, rfl, by clear u13 u1; x_keeps, .inl ⟨.total, rfl, rfl, by omega⟩⟩
    x_run code' 626 1240
    refine .done ⟨rfl, rfl, by clear u13 u1; x_keeps, .inr ⟨?_, by omega, by x_fact, by x_fact⟩⟩
    rfl
  · refine .done ⟨rfl, rfl, by clear u13 u1; x_keeps, .inl ⟨.negative, rfl, rfl, ?_⟩⟩
    rw [BitVec.toInt_eq_toNat_cond, toNat_small wide] at no
    split at no <;> omega

/-- The loop over the amounts. -/
theorem txAmounts {x : TxOut} {xs : List TxOut} {last : Word}
    (code : Linked p CoreBlockAMD64.image heap)
    (rows : Rows (user p) (OutputAt (user p)) 40 b (x :: xs) heap)
    (room : b.toNat + 40 * (x :: xs).length < 2 ^ 63)
    (u6 : u 6 = b) (u1 : u 1 = BitVec.ofNat 64 Consensus.maxMoney)
    (u2 : u 2 = BitVec.ofNat 64 acc) (u13 : u 13 = last) (range : acc ≤ Consensus.maxMoney)
    (end_ : last = b + BitVec.ofNat 64 (40 * (x :: xs).length)) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 626#64, u, g, heap, fs⟩ fun t =>
      t.mem = heap ∧ t.fsBase = fs ∧ Keeps txLoopKept t.regs u ∧
        ((∃ c : TxFault, faultDone c = coreAMD64CheckTransactionBase + 1038#64 ∧
            t.pc = faultBase c ∧ ¬acc + outputSum (x :: xs) ≤ Consensus.maxMoney) ∨
          t.pc = coreAMD64CheckTransactionBase + 1240#64 ∧
            acc + outputSum (x :: xs) ≤ Consensus.maxMoney) := by
  have total (xs : List TxOut) (x : TxOut) (acc : Nat) :
      acc + outputSum (x :: xs) = acc + x.value.toNat + outputSum xs := by
    simp only [outputSum, List.map_cons, List.sum_cons, Nat.add_assoc]
  induction xs generalizing x b acc u g with
  | nil =>
    refine (txAmount code rows.1 u6 u1 u2 u13 range).mono ?_
    rintro t ⟨same, tls, keeps, h⟩
    refine ⟨same, tls, fun n mem => keeps n (.tail _ mem), ?_⟩
    rw [total, show outputSum [] = 0 from rfl, Nat.add_zero]
    rcases h with ⟨c, late, pc, more⟩ | ⟨pc, less, _⟩
    · exact .inl ⟨c, late, pc, by omega⟩
    · rw [ite_eq_left (show last = b + 40#64 from end_)] at pc
      exact .inr ⟨pc, less⟩
  | cons y xs ih =>
    refine (txAmount code rows.1 u6 u1 u2 u13 range).bind ?_
    rintro ⟨_, q, g, _, _⟩ ⟨same, tls, keeps, h⟩
    dsimp only at same tls keeps h
    subst same tls
    rw [total]
    rcases h with ⟨c, late, pc, more⟩ | ⟨pc, less, q6, q2⟩
    · exact .done ⟨rfl, rfl, fun n mem => keeps n (.tail _ mem), .inl ⟨c, late, pc, by omega⟩⟩
    rw [ite_eq_right fun eq => more_rows (by decide) room (end_.symm.trans eq)] at pc
    subst pc
    refine (ih rows.2 (next_room room) q6 ((keeps 1 (by decide)).trans u1) q2
      ((keeps 13 (by decide)).trans u13) less (end_.trans ?_)).mono ?_
    · rw [BitVec.add_assoc]
      exact next_rows
    · rintro t ⟨same, tls, kept, h⟩
      exact ⟨same, tls, fun n mem => (kept n mem).trans (keeps n (.tail _ mem)), h⟩

/-- The test of the amounts. -/
theorem txValued (site : TxSite p H tx r m) (stage : TxStage p H fs 0 r m u heap)
    (ends : TxEnds r m u) (some : tx.body.outputs.val ≠ [])
    (u6 : u 6 = readLE m (r 7 + 24#64) 8) (u2 : u 2 = 0#64)
    (u1 : u 1 = BitVec.ofNat 64 Consensus.maxMoney)
    (fault : ∀ (c : TxFault) u g, faultDone c = coreAMD64CheckTransactionBase + 1038#64 →
      TxStage p H fs 0 r m u heap → ¬tx.TotalOutputValueLeMaxMoney →
      Leads p lib ⟨faultBase c, u, g, heap, fs⟩ post)
    (next : ∀ u g, TxStage p H fs 0 r m u heap → TxEnds r m u → tx.TotalOutputValueLeMaxMoney →
      Leads p lib ⟨coreAMD64CheckTransactionBase + 1240#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 626#64, u, g, heap, fs⟩ post := by
  obtain ⟨_, start, first, last, room, rows⟩ := site.object.outputs
  simp only [BitVec.add_assoc, addLiterals] at last
  have goal : tx.TotalOutputValueLeMaxMoney ↔
      0 + outputSum tx.body.outputs.val ≤ Consensus.maxMoney := by
    rw [Nat.zero_add]
    rfl
  rw [goal] at fault next
  clear goal
  generalize tx.body.outputs.val = xs at *
  obtain ⟨saved, ⟨u4, u12, df⟩, later, step⟩ := stage
  obtain ⟨u5, u14, u3, u13⟩ := ends
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil some
  refine (txAmounts (b := start) (acc := 0) saved.code (rows.frozen later) room (u6.trans first)
    u1 u2 (u13.trans last) (Nat.zero_le _) rfl).bind ?_
  rintro ⟨_, w, g, out, _⟩ ⟨same, tls, keeps, h⟩
  dsimp only at same tls keeps h
  subst same tls
  have regs : TxRegs r w := by constructor <;> x_fact
  have ends : TxEnds r m w := by constructor <;> x_fact
  rcases h with ⟨c, late, rfl, more⟩ | ⟨rfl, less⟩
  · exact fault c _ _ late ⟨saved, regs, later, step⟩ more
  · exact next _ _ ⟨saved, regs, later, step⟩ ends less

end BtcLean.Impl.ISA.X86.Chain
