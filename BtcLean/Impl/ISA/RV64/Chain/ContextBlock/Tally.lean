import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Frame
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Site
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Tallying
import BtcLean.Impl.ISA.RV64.Chain.TransactionLength

/-!
  # The sizes of the transactions in ContextualCheckBlock of Core on RV64

  Checked claims:
  * `tallyLoop`: each of the two loops adds the sizes of all transactions to its counter.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap mid : Memory}
  {r u : Nat → Word} {cell a w last : Word} {b : BtcLean.Block} {P : ChainParams} {rest : Branch}
  {c : Nat} {allow : Bool} {S : List (Word × Nat)}

/-- The function changes a part of its stack. -/
theorem Closing.store (now : Closing p lib H cell c r m u heap)
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488)
    (stateGap : Apart (r 2 - 17488#64, 17488) (r 11, 72)) (stores : Changes S heap mid)
    (inside : ∀ q ∈ S, Part q (r 2 - 17488#64, 17488)) :
    Since H [] (ranges r) c m mid ∧ FreshState p H (r 11) mid := by
  have step : Since H [] S 0 heap mid := .changes stores fun q mem =>
    taken_part (now.step.owned stackTaken) (inside q mem)
  exact ⟨now.step.trans (d := 0) step (by simp) fun q mem => .inl ⟨_, by simp, inside q mem⟩,
    now.fresh.since step fun q mem => stateGap.mono (inside q mem)⟩

set_option maxRecDepth 65536 in
/-- The size of one transaction. -/
theorem tallyStep {tx : Tx} (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488)
    (stateGap : Apart (r 2 - 17488#64, 17488) (r 11, 72)) (inverses : Inverses p m)
    (now : Tallying allow p lib H cell c r m u heap) (ref : TxRefAt p a tx heap)
    (cursor : u (tallyCursor allow) = a) (end_ : u 19 = last)
    (total : readLE heap (tallyCounter r allow) 8 = w) :
    Leads p lib ⟨tallyHead allow, u, heap⟩ (Reached (if last = a + 16#64 then tallyExit allow
      else tallyHead allow) fun u' heap' =>
        Tallying allow p lib H cell c r m u' heap' ∧ u' (tallyCursor allow) = a + 16#64 ∧
        Keeps (tallyKept allow) u' u ∧ Frozen p heap heap' ∧
        readLE heap' (tallyCounter r allow) 8 = w + BitVec.ofNat 64 (wantedSize allow tx)) := by
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid)
    stackTaken stateGap
  obtain ⟨⟨saved, u2, u9, u20, u21, kept, later, step, fresh⟩, stream, target⟩ := now
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := saved
  obtain ⟨⟨shown, fixed⟩, d, ptr, object⟩ := ref
  have code' := code .contextualCheckBlock
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have inverses := inverses.frozen later
  have old : Later p heap heap := .refl
  cases allow
  · simp only [tallyBase, tallyStream] at stream target
    simp only [tallyCounter] at total target
    simp only [tallyCursor] at cursor
    change Leads p lib ⟨coreRV64ContextualCheckBlockBase + 800#64, u, heap⟩ _
    have place (q : Nat → Word) (q1 : (q 1).toNat % 2 = 0) (q2 : q 2 = r 2 - 800#64)
        (q11 : q 11 = r 2 - 720#64) : Chain.Site p (r 2 - 752#64) q heap := by
      refine ⟨q1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [q2, q11]
      case refine_3 => rv_fact
      all_goals region
    rv_run code'
    rv_call (leads_transactionLength (counter := r 2 - 752#64) (allow := false) (tx := tx) host code
      inverses (place _ ?_ ?_ ?_)) with q out changes added
    rw [total] at added
    have step := store [(r 2 - 752#64, 8), (r 2 - 960#64, 160)] out (by region)
      (by simpa using ⟨by region, by region⟩)
    rv_run code' 800 818
    refine .done ⟨by dsimp only; split <;> rfl, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by assumption, step.1,
      step.2⟩, ?_, ?_⟩, ?_, ?_, by assumption, added⟩
    case refine_6 => dsimp only; rv_keeps
    case refine_10 =>
      change Keeps [8, 19, 22, 23] _ u
      dsimp only
      rv_keeps
    case refine_1 => constructor <;> rv_fact
    case refine_7 =>
      change _ = r 2 - 720#64
      dsimp only [tallyBase]
      rv_fact
    case refine_8 =>
      change readLE out (r 2 - 720#64 + 8#64) 8 = r 2 - 752#64
      rv_fact
    case refine_9 =>
      dsimp only [tallyCursor]
      rv_fact
    all_goals rv_fact
  · simp only [tallyBase, tallyStream] at stream target
    simp only [tallyCounter] at total target
    simp only [tallyCursor] at cursor
    change Leads p lib ⟨coreRV64ContextualCheckBlockBase + 862#64, u, heap⟩ _
    have place (q : Nat → Word) (q1 : (q 1).toNat % 2 = 0) (q2 : q 2 = r 2 - 800#64)
        (q11 : q 11 = r 2 - 736#64) : Chain.Site p (r 2 - 744#64) q heap := by
      refine ⟨q1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [q2, q11]
      case refine_3 => rv_fact
      all_goals region
    rv_run code'
    rv_call (leads_transactionLength (counter := r 2 - 744#64) (allow := true) (tx := tx) host code
      inverses (place _ ?_ ?_ ?_)) with q out changes added
    rw [total] at added
    have step := store [(r 2 - 744#64, 8), (r 2 - 960#64, 160)] out (by region)
      (by simpa using ⟨by region, by region⟩)
    rv_run code' 862 878
    refine .done ⟨by dsimp only; split <;> rfl, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by assumption, step.1,
      step.2⟩, ?_, ?_⟩, ?_, ?_, by assumption, added⟩
    case refine_6 => dsimp only; rv_keeps
    case refine_10 =>
      change Keeps [18, 19, 22] _ u
      dsimp only
      rv_keeps
    case refine_1 => constructor <;> rv_fact
    case refine_7 =>
      change _ = r 2 - 736#64
      dsimp only [tallyBase]
      rv_fact
    case refine_8 =>
      change readLE out (r 2 - 736#64 + 8#64) 8 = r 2 - 744#64
      rv_fact
    case refine_9 =>
      dsimp only [tallyCursor]
      rv_fact
    all_goals rv_fact

/-- The sizes of all transactions. -/
theorem tallyLoop {xs : List Tx} {tx : Tx}
    (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488)
    (stateGap : Apart (r 2 - 17488#64, 17488) (r 11, 72)) (inverses : Inverses p m)
    (now : Tallying allow p lib H cell c r m u heap)
    (rows : Rows p (TxRefAt p) 16 a (tx :: xs) heap)
    (room : a.toNat + 16 * (tx :: xs).length < 2 ^ 63) (cursor : u (tallyCursor allow) = a)
    (end_ : u 19 = last) (behind : last = a + BitVec.ofNat 64 (16 * (tx :: xs).length))
    (total : readLE heap (tallyCounter r allow) 8 = w) :
    Leads p lib ⟨tallyHead allow, u, heap⟩ (Reached (tallyExit allow) fun u' heap' =>
      Tallying allow p lib H cell c r m u' heap' ∧ Keeps (tallyKept allow) u' u ∧
      Frozen p heap heap' ∧ readLE heap' (tallyCounter r allow) 8 =
        w + BitVec.ofNat 64 ((tx :: xs).map (wantedSize allow)).sum) := by
  induction xs generalizing tx a w u heap with
  | nil =>
    refine (tallyStep stack stackTaken stateGap inverses now rows.1 cursor end_ total).mono ?_
    rintro ⟨_, q, out⟩ ⟨pc, now, _, keeps, old, total⟩
    rw [ite_eq_left (show last = a + 16#64 from behind)] at pc
    exact ⟨pc, now, keeps, old, by simpa using total⟩
  | cons y xs ih =>
    refine (tallyStep stack stackTaken stateGap inverses now rows.1 cursor end_ total).bind ?_
    rintro ⟨_, q, out⟩ ⟨pc, now', next, keeps, old, total⟩
    dsimp only at pc now' next keeps old total
    rw [ite_eq_right fun eq => more_rows (by decide) room (behind.symm.trans eq)] at pc
    subst pc
    rw [List.map_cons, List.sum_cons, BitVec.ofNat_add, ← BitVec.add_assoc]
    refine (ih now' (rows.2.frozen old) (next_room room) next ?_ ?_ total).mono ?_
    · rw [keeps 19 (by cases allow <;> decide), end_]
    · rw [behind, BitVec.add_assoc]
      exact next_rows
    · rintro ⟨_, q', out'⟩ ⟨pc, now, more, old', total⟩
      exact ⟨pc, now, keeps_after more keeps, old.trans old', total⟩

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
