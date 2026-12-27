import BtcLean.Impl.ISA.RV64.Chain.CheckTransaction
import BtcLean.Impl.ISA.X86.Chain.Ruled
import BtcLean.Impl.ISA.X86.Chain.TxEnd

/-!
  # CheckTransaction in Core on x86-64

  Checked claim:
  * `leads_checkTransaction`: the function decides `Tx.CheckTransaction`. If the
    transaction fails a check, the state records the code `TX_CONSENSUS`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since SetAt Shape TxFault ShortState nodes taken_part few_inputs
  room_fewer set_new fixed_copy)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {fs : Word} {tx : Tx} {f g : Flags} {t : Shape} {key : Word → OutPoint}
  {c : Nat}

/-- What a rejection needs. -/
theorem TxStage.rejecting (site : TxSite p H tx r m) (stage : TxStage p H fs c r m u heap)
    (room : ∃ k, H.room m (k + (c + 3))) (f : TxFault) : Rejecting p H f r u heap := by
  obtain ⟨saved, regs, later, step⟩ := stage
  have away : ∀ q ∈ [(r 4 - 4824#64, 4824)], Apart q (r 6, 72) := by
    simpa using site.stateGap.mono (.head (by decide))
  exact ⟨saved.code, (site.desk f).since step,
    { site.deep f with taken := step.owned (site.deep f).taken },
    site.state.since step away, site.texts.frozen later, site.repeated.frozen later,
    step.left room, regs⟩

/-- The changes of the function up to the end of a rejection. -/
theorem TxStage.rejected {f : TxFault} {w : Nat → Word} {fin : Memory} (host : Host p lib fs)
    (site : TxSite p H tx r m) (stage : TxStage p H fs c r m u heap)
    (over : TxFaultDone p H f r heap w fin) :
    InsertSaved p fs r m fin ∧ Since H [] [(r 6, 72), (r 4 - 4824#64, 4824)] (c + 3) m fin := by
  obtain ⟨saved, _, _, step⟩ := stage
  obtain ⟨_, _, _, code, same, last, _⟩ := over
  have stack := site.stack
  have gap := site.stateGap
  refine ⟨saved.copied host same ?_, ?_⟩
  · refine last.copy (step.owned (taken_part site.stackTaken (by region))) ?_
    simp only [txDesk, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨by region, ?_, by region, by region⟩
    cases f <;> dsimp only [faultSlot] <;> region
  · refine (step.parts (T := [(r 6, 72), (r 4 - 4824#64, 4824)]) ?_).before last ?_
    · simp [Part.refl]
    · simp only [txDesk, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, forall_eq_or_imp, forall_eq]
      refine ⟨.inl .refl, .inr ?_, .inr (by region), .inr (by region)⟩
      cases f <;> dsimp only [faultSlot] <;> region

/-- The result of the function. The strings of a rejection are short. -/
abbrev TxChecked (p : Permissions) (H : Heap (UserData p)) (tx : Tx) (r : Nat → Word) (f : Flags)
    (m : Memory) (fs : Word) : State → Prop :=
  Handed H ⟨coreAMD64CheckTransactionBase, r, f, m, fs⟩ (ruledRanges (r 6) [] (r 4 - 4824#64, 4824))
    fun q heap => Ruled p H tx.CheckTransaction (r 6) 1#64 [] (r 4 - 4824#64, 4824)
      (tx.body.inputs.val.length + 3) m q heap ∧
        ((q 0).setWidth 8 = 0#8 → ShortState (r 6) heap)

/-- A rejection before the function makes the set. -/
theorem txFaultEarly (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (site : TxSite p H tx r m) (room : ∃ k, H.room m (k + (tx.body.inputs.val.length + 3)))
    (stage : TxStage p H fs 0 r m u heap) (not : ¬tx.CheckTransaction) (c : TxFault)
    (early : faultDone c = coreAMD64CheckTransactionBase + 1038#64) :
    Leads p lib ⟨faultBase c, u, g, heap, fs⟩ (TxChecked p H tx r f m fs) := by
  refine from_there (txReject c host heaps (stage.rejecting site (room.imp fun k all => ?_) c)) ?_
  · rw [Nat.zero_add]
    exact room_fewer (n := tx.body.inputs.val.length) (by
      rwa [Nat.add_assoc, Nat.add_comm 3])
  intro w g fin over
  rw [early]
  obtain ⟨saved, step⟩ := stage.rejected host site over
  refine txExit host site saved over.u4 over.df fun q g q0 q4 all df => ?_
  have low : (q 0).setWidth 8 = 0#8 := by rw [q0, over.u13]; rfl
  have judged : Ruled p H tx.CheckTransaction (r 6) 1#64 [] (r 4 - 4824#64, 4824)
      (tx.body.inputs.val.length + 3) m q fin :=
    .inr ⟨not, low, step.less (by omega), over.rejected.before stage.step⟩
  exact handed_back rfl q4 all df judged.keeps ⟨judged, fun _ => over.short⟩

/-- A rejection after the function has made the set. -/
theorem txFaultLate (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (site : TxSite p H tx r m)
    (room : ∃ k, H.room m (k + (tx.body.inputs.val.length + 3))) {ds : List OutPoint}
    (stage : TxSetStage p H fs c r m ds t key u heap) (less : c ≤ tx.body.inputs.val.length)
    (count : ds.length ≤ tx.body.inputs.val.length)
    (small : tx.body.inputs.val.length + 1 < 2 ^ 18) (not : ¬tx.CheckTransaction) (d : TxFault)
    (late : faultDone d = coreAMD64CheckTransactionBase + 1522#64) :
    Leads p lib ⟨faultBase d, u, g, heap, fs⟩ (TxChecked p H tx r f m fs) := by
  refine from_there (txReject d host heaps
    (stage.toTxStage.rejecting site (room.imp fun k all => ?_) d)) ?_
  · exact room_fewer (n := tx.body.inputs.val.length - c) (by
      rwa [Nat.add_assoc, show c + 3 + (tx.body.inputs.val.length - c) =
        tx.body.inputs.val.length + 3 by omega])
  intro w g fin over
  rw [late]
  obtain ⟨saved, step⟩ := stage.toTxStage.rejected host site over
  have length : t.list.length = ds.length := by
    rw [← stage.same.length_eq, List.length_map]
  have set : SetAt (user p) H (r 4 - 208#64) t key m fin := by
    refine stage.set.since (stage.step.owned stage.set.taken) over.step ?_ ?_
    · have desk := site.desk d
      simp only [txDesk, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨desk.stateTaken, desk.oneTaken, desk.twoTaken,
        taken_part site.stackTaken (by have := site.stack; region)⟩
    · have gap := site.stateGap
      have stack := site.stack
      simp only [txDesk, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨by region, ?_, by region, by region⟩
      cases d <;> dsimp only [faultSlot] <;> region
  refine txDrop host heaps site saved over.u4 over.df over.u13 set step (by omega)
    fun q g last q0 q4 all df drop => ?_
  have low : (q 0).setWidth 8 = 0#8 := by rw [q0]; rfl
  have own := step.owned site.state.taken
  have gap : ∀ s ∈ nodes t.list ++ [(r 4 - 4824#64, 4560)], Apart s (r 6, 72) := fun s mem => by
    have gap := site.stateGap
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
      exact (set.gap site.state.taken inside).symm
    · rw [List.mem_singleton.mp mem]
      region
  have rejected := (over.rejected.after drop own gap fun s mem => ?_).before stage.step
  · have total := (step.trans drop (set_new set) (by simpa using .inl (.inr (by region)))).less
      (d := tx.body.inputs.val.length + 3) (by omega)
    have judged : Ruled p H tx.CheckTransaction (r 6) 1#64 [] (r 4 - 4824#64, 4824)
        (tx.body.inputs.val.length + 3) m q last := .inr ⟨not, low, total, rejected⟩
    exact handed_back rfl q4 all df judged.keeps
      ⟨judged, fun _ => over.short.after drop own gap⟩
  · obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
    exact ⟨Nat.succ_pos 71, H.inside heap y 72 (stage.set.live y inside)⟩

/-- The function accepts the transaction. -/
theorem txAccept (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (site : TxSite p H tx r m) {ds : List OutPoint}
    (stage : TxSetStage p H fs c r m ds t key u heap)
    (u13 : u 13 = 1#64) (less : c ≤ tx.body.inputs.val.length)
    (count : ds.length ≤ tx.body.inputs.val.length)
    (small : tx.body.inputs.val.length + 1 < 2 ^ 18) (ok : tx.CheckTransaction) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 1522#64, u, g, heap, fs⟩
      (TxChecked p H tx r f m fs) := by
  have length : t.list.length = ds.length := by
    rw [← stage.same.length_eq, List.length_map]
  have stack := site.stack
  refine txDrop host heaps site stage.saved stage.regs.u4 stage.regs.df u13 stage.set stage.step
    (by omega) fun q g last q0 q4 all df drop => ?_
  have low : (q 0).setWidth 8 = 1#8 := by rw [q0]; rfl
  have total := (stage.step.trans drop (set_new stage.set) (by simpa using .inl (by region))).less
    (d := tx.body.inputs.val.length + 3) (by omega)
  have judged : Ruled p H tx.CheckTransaction (r 6) 1#64 [] (r 4 - 4824#64, 4824)
      (tx.body.inputs.val.length + 3) m q last := .inl ⟨ok, low, total⟩
  exact handed_back rfl q4 all df judged.keeps
    ⟨judged, fun low' => absurd (low.symm.trans low') (by decide)⟩

/-- `CheckTransaction` decides `Tx.CheckTransaction`. A failed check records the code
`TX_CONSENSUS` in the state. -/
theorem leads_checkTransaction (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (cover : SetCover p lib H) (site : TxSite p H tx r m)
    (room : ∃ k, H.room m (k + (tx.body.inputs.val.length + 3))) :
    Leads p lib ⟨coreAMD64CheckTransactionBase, r, f, m, fs⟩ (TxChecked p H tx r f m fs) := by
  have heaps := cover.heaps
  refine txStart host code site (fun u g heap stage none => ?_) (fun u g heap stage none => ?_)
    fun u g heap stage ends u15 someIn someOut => ?_
  · exact txFaultEarly host heaps site room stage (fun ok => ok.1 none) .noInputs rfl
  · exact txFaultEarly host heaps site room stage (fun ok => ok.2.1 none) .noOutputs rfl
  refine txSized host site stage ends u15 someIn someOut (fun u g heap stage large => ?_)
    fun u g heap stage ends fits u6 u2 u1 => ?_
  · exact txFaultEarly host heaps site room stage (fun ok => large ok.2.2.1) .oversize rfl
  have small := few_inputs fits
  refine txValued site stage ends someOut u6 u2 u1 (fun c u g early stage more => ?_)
    fun u g stage ends sum => ?_
  · exact txFaultEarly host heaps site room stage (fun ok => more ok.2.2.2.1) c early
  refine txSetMade host site stage ends fun u g heap stage u5 u14 u3 u15 => ?_
  obtain ⟨_, start, first, last, space, rows⟩ := site.object.inputs
  have spends : tx.body.spends = tx.body.inputs.val.map (·.prevout) := rfl
  obtain ⟨x, xs, list⟩ := List.exists_cons_of_ne_nil someIn
  have count : ((x :: xs).map (·.prevout)).length = tx.body.inputs.val.length := by
    rw [List.length_map, list]
  refine txSetFill (x := x) (xs := xs) (ds := []) host cover site stage (list ▸ rows)
    (list ▸ space) u5 (u14.trans first) (u3.trans last) u15 (by rw [list])
    (room.imp fun k all => ?_) (fun q g fin c ds t key stage le lt twice => ?_)
    fun q g fin t key stage q5 q13 => ?_
  · rw [List.nil_append, count]
    exact room_fewer (n := 3) (by rwa [Nat.add_assoc])
  · rw [List.nil_append, count] at le
    refine txFaultLate host heaps site room stage le (by omega) small (fun ok => twice ?_)
      .duplicate rfl
    have distinct := ok.2.2.2.2.1
    rwa [Tx.AllInputOutpointsDistinct, spends, list] at distinct
  rw [List.nil_append, count] at stage
  have distinct : tx.AllInputOutpointsDistinct := by
    rw [Tx.AllInputOutpointsDistinct, spends, list]
    exact stage.distinct
  refine (txCoinbase stage.saved.code site.object stage.later someIn q5).bind ?_
  rintro ⟨_, w, g, fin', seg⟩ ⟨same, tls, keeps, h⟩
  dsimp only at same tls keeps h
  subst same tls
  have stage : TxSetStage p H seg tx.body.inputs.val.length r m
      ((x :: xs).map (·.prevout)) t key w fin' := by
    obtain ⟨u4, u12, df⟩ := stage.regs
    exact { stage with regs := ⟨by x_fact, by x_fact, by x_fact⟩ }
  rcases h with ⟨rfl, ok⟩ | ⟨c, which, rfl, bad⟩
  · exact txAccept host heaps site stage (by x_fact) (Nat.le_refl _) (Nat.le_of_eq count) small
      ⟨someIn, someOut, fits, sum, distinct, ok⟩
  · refine txFaultLate host heaps site room stage (Nat.le_refl _) (Nat.le_of_eq count) small
      (fun ok => bad ok.2.2.2.2.2) c ?_
    rcases which with rfl | rfl <;> rfl

end BtcLean.Impl.ISA.X86.Chain
