import BtcLean.Impl.ISA.RV64.Chain.TxEnd
import BtcLean.Impl.ISA.RV64.Chain.TxSet

/-!
  # CheckTransaction in Core on RV64

  Checked claim:
  * `leads_checkTransaction`: the function decides `Tx.CheckTransaction`. If the
    transaction fails a check, the state records the code `TX_CONSENSUS`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell : Word} {tx : Tx} {t : Shape} {key : Word → OutPoint} {c : Nat}

/-- The size limit bounds the number of inputs. -/
theorem few_inputs (small : tx.strippedSize * Consensus.witnessScaleFactor ≤
    Consensus.maxBlockWeight) : tx.body.inputs.val.length + 1 < 2 ^ 18 := by
  have each (xs : List TxIn) : 4 * xs.length ≤ inputsSize xs := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      change 4 * (xs.length + 1) ≤ inputSize x + inputsSize xs
      have : 4 ≤ inputSize x := by
        unfold inputSize
        omega
      omega
  have := each tx.body.inputs.val
  rw [stripped_parts] at small
  simp only [Consensus.witnessScaleFactor, Consensus.maxBlockWeight] at small
  omega

/-- What a rejection needs. -/
theorem TxStage.rejecting (heaps : lib.Covers (heapLibrary H)) (site : TxSite p H tx r m)
    (stage : TxStage p lib H cell c r m u heap) (room : ∃ k, H.room m (k + (c + 3)))
    (f : TxFault) : Rejecting p lib H cell f r u heap := by
  obtain ⟨saved, regs, later, step⟩ := stage
  exact ⟨saved.host, saved.code, heaps, (site.desk f).since step,
    site.state.since step (by simpa using site.stateGap), site.texts.frozen later, step.left room,
    regs⟩

/-- The changes of the function up to the end of a rejection. -/
theorem TxStage.rejected {f : TxFault} {w : Nat → Word} {fin : Memory} (site : TxSite p H tx r m)
    (stage : TxStage p lib H cell c r m u heap) (over : TxFaultDone p lib H cell f r heap w fin) :
    TxSaved p lib cell r fin ∧ Since H [] [(r 11, 72), (r 2 - 4816#64, 4816)] (c + 3) m fin := by
  obtain ⟨saved, _, _, step⟩ := stage
  obtain ⟨_, _, host, code, same, last, _⟩ := over
  have stack := site.stack
  have gap := site.stateGap
  refine ⟨saved.copied host code ?_ (fixed_copy same saved.host.guardFixed), ?_⟩
  · refine last.copy (step.owned (taken_part site.stackTaken (by region))) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨by region, ?_, by region, by region⟩
    cases f <;> dsimp only [TxFault.slot] <;> region
  · refine (step.parts (T := [(r 11, 72), (r 2 - 4816#64, 4816)]) ?_).before last ?_
    · simp [Part.refl]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq]
      refine ⟨.inl .refl, .inr ?_, .inr (by region), .inr (by region)⟩
      cases f <;> dsimp only [TxFault.slot] <;> region

/-- The nodes of the set were not in use at the start. -/
theorem set_new {h : Word} (set : SetAt p H h t key m heap) :
    ∀ b ∈ nodes t.list, 0 < b.2 ∧ Unused H m b := fun b mem => by
  obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
  exact ⟨Nat.succ_pos 71, set.new y inside⟩

/-- The result of the function. The strings of a rejection are short. -/
abbrev TxChecked (p : Permissions) (H : Heap (Data p)) (tx : Tx) (r : Nat → Word) (m : Memory) :
    State → Prop :=
  Handed H ⟨coreRV64CheckTransactionBase, r, m⟩ (judgedRanges (r 11) [] (r 2 - 4816#64, 4816))
    fun q heap => Judged p H tx.CheckTransaction (r 11) 1#64 [] (r 2 - 4816#64, 4816)
      (tx.body.inputs.val.length + 3) m q heap ∧ (q 10 = 0#64 → ShortState (r 11) heap)

/-- A rejection before the function makes the set. -/
theorem txFaultEarly (heaps : lib.Covers (heapLibrary H)) (site : TxSite p H tx r m)
    (room : ∃ k, H.room m (k + (tx.body.inputs.val.length + 3)))
    (stage : TxStage p lib H cell 0 r m u heap) (not : ¬tx.CheckTransaction) (f : TxFault)
    (early : f.done = coreRV64CheckTransactionBase + 574#64) :
    Leads p lib ⟨f.base, u, heap⟩ (TxChecked p H tx r m) := by
  refine (txReject f (stage.rejecting heaps site (room.imp fun k all => ?_) f)).bind ?_
  · rw [Nat.zero_add]
    exact room_fewer (n := tx.body.inputs.val.length) (by
      rwa [Nat.add_assoc, Nat.add_comm 3])
  rintro ⟨_, w, fin⟩ ⟨pc, over⟩
  dsimp only at pc over
  rw [early] at pc
  subst pc
  obtain ⟨saved, step⟩ := stage.rejected site over
  refine txExit site.stack saved over.regs over.u20 fun q q10 q2 all => ?_
  have judged : Judged p H tx.CheckTransaction (r 11) 1#64 [] (r 2 - 4816#64, 4816)
      (tx.body.inputs.val.length + 3) m q fin :=
    .inr ⟨not, q10, step.less (by omega), over.rejected.before stage.step⟩
  exact handed_back site.link rfl q2 all judged.keeps ⟨judged, fun _ => over.short⟩

/-- A rejection after the function has made the set. -/
theorem txFaultLate (heaps : lib.Covers (heapLibrary H)) (site : TxSite p H tx r m)
    (room : ∃ k, H.room m (k + (tx.body.inputs.val.length + 3))) {ds : List OutPoint}
    (stage : TxSetStage p lib H cell c r m ds t key u heap) (less : c ≤ tx.body.inputs.val.length)
    (count : ds.length ≤ tx.body.inputs.val.length)
    (small : tx.body.inputs.val.length + 1 < 2 ^ 18) (not : ¬tx.CheckTransaction) (f : TxFault)
    (late : f.done = coreRV64CheckTransactionBase + 944#64) :
    Leads p lib ⟨f.base, u, heap⟩ (TxChecked p H tx r m) := by
  refine (txReject f (stage.toTxStage.rejecting heaps site (room.imp fun k all => ?_) f)).bind ?_
  · exact room_fewer (n := tx.body.inputs.val.length - c) (by
      rwa [Nat.add_assoc, show c + 3 + (tx.body.inputs.val.length - c) =
        tx.body.inputs.val.length + 3 by omega])
  rintro ⟨_, w, fin⟩ ⟨pc, over⟩
  dsimp only at pc over
  rw [late] at pc
  subst pc
  obtain ⟨saved, step⟩ := stage.toTxStage.rejected site over
  have length : t.list.length = ds.length := by
    rw [← stage.same.length_eq, List.length_map]
  have set : SetAt p H (r 2 - 224#64) t key m fin := by
    refine stage.set.since (stage.step.owned stage.set.taken) over.step ?_ ?_
    · have desk := site.desk f
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨desk.stateTaken, desk.oneTaken, desk.twoTaken, desk.stackTaken⟩
    · have gap := site.stateGap
      have stack := site.stack
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨by region, ?_, by region, by region⟩
      cases f <;> dsimp only [TxFault.slot] <;> region
  refine txDrop heaps site saved over.regs over.u20 set step (by omega)
    fun q last q10 q2 all drop => ?_
  have own := step.owned site.state.taken
  have gap : ∀ s ∈ nodes t.list ++ [(r 2 - 4816#64, 4544)], Apart s (r 11, 72) := fun s mem => by
    have gap := site.stateGap
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
      exact (set.gap site.state.taken inside).symm
    · rw [List.mem_singleton.mp mem]
      region
  have rejected := (over.rejected.after drop own gap fun s mem => ?_).before stage.step
  · have total := (step.trans drop (set_new set) (by simpa using .inl (.inr (by region)))).less
      (d := tx.body.inputs.val.length + 3) (by omega)
    have judged : Judged p H tx.CheckTransaction (r 11) 1#64 [] (r 2 - 4816#64, 4816)
        (tx.body.inputs.val.length + 3) m q last := .inr ⟨not, q10, total, rejected⟩
    exact handed_back site.link rfl q2 all judged.keeps
      ⟨judged, fun _ => over.short.after drop own gap⟩
  · obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
    exact ⟨Nat.succ_pos 71, H.inside heap y 72 (stage.set.live y inside)⟩

/-- The function accepts the transaction. -/
theorem txAccept (heaps : lib.Covers (heapLibrary H)) (site : TxSite p H tx r m)
    {ds : List OutPoint} (stage : TxSetStage p lib H cell c r m ds t key u heap)
    (u20 : u 20 = 1#64) (less : c ≤ tx.body.inputs.val.length)
    (count : ds.length ≤ tx.body.inputs.val.length)
    (small : tx.body.inputs.val.length + 1 < 2 ^ 18) (ok : tx.CheckTransaction) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 944#64, u, heap⟩ (TxChecked p H tx r m) := by
  have length : t.list.length = ds.length := by
    rw [← stage.same.length_eq, List.length_map]
  have stack := site.stack
  refine txDrop heaps site stage.saved stage.regs u20 stage.set stage.step (by omega)
    fun q last q10 q2 all drop => ?_
  have total := (stage.step.trans drop (set_new stage.set) (by simpa using .inl (by region))).less
    (d := tx.body.inputs.val.length + 3) (by omega)
  have judged : Judged p H tx.CheckTransaction (r 11) 1#64 [] (r 2 - 4816#64, 4816)
      (tx.body.inputs.val.length + 3) m q last := .inl ⟨ok, q10, total⟩
  exact handed_back site.link rfl q2 all judged.keeps
    ⟨judged, fun q10' => absurd (q10.symm.trans q10') (by decide)⟩

/-- `CheckTransaction` decides `Tx.CheckTransaction`. A failed check records the code
`TX_CONSENSUS` in the state. -/
theorem leads_checkTransaction (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : SetCover p lib H) (site : TxSite p H tx r m)
    (room : ∃ k, H.room m (k + (tx.body.inputs.val.length + 3))) :
    Leads p lib ⟨coreRV64CheckTransactionBase, r, m⟩ (TxChecked p H tx r m) := by
  have heaps := cover.heaps
  refine txStart host code site (fun u heap stage none => ?_) (fun u heap stage none => ?_)
    fun u heap stage ends someIn someOut => ?_
  · exact txFaultEarly heaps site room stage (fun ok => ok.1 none) .noInputs rfl
  · exact txFaultEarly heaps site room stage (fun ok => ok.2.1 none) .noOutputs rfl
  refine txSized site stage ends someIn someOut (fun u heap stage large => ?_)
    fun u heap stage ends fits u12 u14 => ?_
  · exact txFaultEarly heaps site room stage (fun ok => large ok.2.2.1) .oversize rfl
  have small := few_inputs fits
  refine txValued site stage ends someOut u12 u14 (fun f u early stage more => ?_)
    fun u stage ends sum => ?_
  · exact txFaultEarly heaps site room stage (fun ok => more ok.2.2.2.1) f early
  refine txSetMade site stage ends fun u heap stage u9 u22 u8 u21 => ?_
  obtain ⟨_, start, first, last, space, rows⟩ := site.object.inputs
  have spends : tx.body.spends = tx.body.inputs.val.map (·.prevout) := rfl
  obtain ⟨x, xs, list⟩ := List.exists_cons_of_ne_nil someIn
  have count : ((x :: xs).map (·.prevout)).length = tx.body.inputs.val.length := by
    rw [List.length_map, list]
  refine txSetFill (x := x) (xs := xs) (ds := []) cover site stage (list ▸ rows) (list ▸ space) u9
    (u22.trans first) (u8.trans last) u21 (by rw [list]) (room.imp fun k all => ?_)
    (fun q fin c ds t key stage le lt twice => ?_) fun q fin t key stage q9 q20 => ?_
  · rw [List.nil_append, count]
    exact room_fewer (n := 3) (by rwa [Nat.add_assoc])
  · rw [List.nil_append, count] at le
    refine txFaultLate heaps site room stage le (by omega) small (fun ok => twice ?_) .duplicate rfl
    have distinct := ok.2.2.2.2.1
    rwa [Tx.AllInputOutpointsDistinct, spends, list] at distinct
  rw [List.nil_append, count] at stage
  have distinct : tx.AllInputOutpointsDistinct := by
    rw [Tx.AllInputOutpointsDistinct, spends, list]
    exact stage.distinct
  refine (txCoinbase stage.saved.code site.object stage.later someIn q9).bind ?_
  rintro ⟨_, w, fin'⟩ ⟨same, keeps, h⟩
  dsimp only at same keeps h
  subst same
  have stage : TxSetStage p lib H cell tx.body.inputs.val.length r m
      ((x :: xs).map (·.prevout)) t key w fin' := by
    obtain ⟨u2, u18, u19, kept⟩ := stage.regs
    refine { stage with regs := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ }
  rcases h with ⟨rfl, ok⟩ | ⟨f, which, rfl, bad⟩
  · exact txAccept heaps site stage (by rv_fact) (Nat.le_refl _) (Nat.le_of_eq count) small
      ⟨someIn, someOut, fits, sum, distinct, ok⟩
  · refine txFaultLate heaps site room stage (Nat.le_refl _) (Nat.le_of_eq count) small
      (fun ok => bad ok.2.2.2.2.2) f ?_
    rcases which with rfl | rfl <;> rfl

end BtcLean.Impl.ISA.RV64.Chain
