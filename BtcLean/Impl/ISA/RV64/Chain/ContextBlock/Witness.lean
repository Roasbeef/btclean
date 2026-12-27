import BtcLean.Impl.ISA.RV64.Chain.CheckWitness
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Closing
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Frame
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Halted
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Site

/-!
  # The call of CheckWitnessMalleation in ContextualCheckBlock of Core on RV64

  Checked claims:
  * `witness`: the function rejects exactly the blocks with a wrong witness commitment.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CheckWitness (checkCost Committed)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell a n : Word} {b : BtcLean.Block} {P : ChainParams} {rest : Branch}
  {c : Nat} {post : State → Prop}

/-- The ranges that the function may change. -/
abbrev touched (r : Nat → Word) : List (Word × Nat) := (r 10 + 105#64, 1) :: ranges r

/-- What the caller provides survives the work of the function. -/
theorem Site.later (site : Site p H P a rest b r m) (later : Later p m heap)
    (step : Since H [] (touched r) c m heap)
    (flag : Flag p H (r 10 + 105#64) (Committed b) heap) (fresh : FreshState p H (r 11) heap) :
    Site p H P a rest b r heap :=
  { site with
    stackTaken := step.owned site.stackTaken
    header := site.header.frozen later
    txs := site.txs.frozen later
    flag := flag
    manager := site.manager.frozen later
    branch := site.branch.frozen later
    state := fresh
    finality := site.finality.frozen later
    texts := site.texts.frozen later
    commitment := site.commitment.frozen later
    inverses := site.inverses.frozen later }

/-- The flag is valid after steps in the ranges of the function. -/
theorem Site.valid (site : Site p H P a rest b r m) (step : Since H [] (ranges r) c m heap) :
    Flag p H (r 10 + 105#64) (Committed b) heap := by
  have copy := step.copy site.flag.taken (by simpa using ⟨site.flagState, site.flagGap⟩)
  have same : readLE heap (r 10 + 105#64) 1 = readLE m (r 10 + 105#64) 1 := by rv_fact
  exact ⟨site.flag.own, step.owned site.flag.taken, same ▸ site.flag.value⟩

/-- What the witness check needs. -/
private theorem inner (site : Site p H P a rest b r m) (stage : Stage p lib H cell n c r m u heap)
    {q : Nat → Word} (q1 : (q 1).toNat % 2 = 0) (q2 : q 2 = r 2 - 800#64) (q10 : q 10 = r 10)
    (q11 : q 11 ≠ 0#64 ↔ P.scriptFlags.segwitHeight ≤ rest.length) (q12 : q 12 = r 11) :
    CheckWitness.Site p H P.scriptFlags.segwitHeight rest.length b q heap := by
  have stack := site.stack
  have part : Part (r 2 - 17488#64, 16688) (r 2 - 17488#64, 17488) := by region
  have low : r 2 - 800#64 - 16688#64 = r 2 - 17488#64 := by
    rw [BitVec.sub_sub]
    rfl
  constructor
  all_goals try simp only [q2, q10, q12, low]
  case link => exact q1
  case stack => region
  case stackTaken => exact taken_part (stage.step.owned site.stackTaken) part
  case txs => exact site.txs.frozen stage.later
  case flag => exact site.valid stage.step
  case flagGap => exact site.flagGap.mono part
  case wanted => exact q11
  case state => exact stage.fresh
  case stateGap => exact site.stateGap.mono part
  case flagState => exact site.flagState
  case texts => exact site.commitment.frozen stage.later
  case inverses => exact site.inverses.frozen stage.later
  case few => exact site.few
  case spends => exact site.spends
  case short => exact site.short

/-- The ranges that the witness check may change. -/
private abbrev called (r : Nat → Word) : List (Word × Nat) :=
  [(r 10 + 105#64, 1), (r 11, 72), (r 2 - 17488#64, 16688)]

/-- The outcome of the witness check for the caller. -/
private theorem outcome {q w : Nat → Word} {mid : Memory} {segwit height : Nat}
    (q2 : q 2 = r 2 - 800#64) (q10 : q 10 = r 10) (q12 : q 12 = r 11)
    (checked : CheckWitness.Checked p H segwit height b q heap w mid) :
    Since H [] (called r) (checkCost b) heap mid ∧ Flag p H (r 10 + 105#64) (Committed b) mid ∧
      ((b.WitnessMalleationChecked segwit height ∧ w 10 = 1#64 ∧ FreshState p H (r 11) mid) ∨
        (¬b.WitnessMalleationChecked segwit height ∧ w 10 = 0#64 ∧
          RejectedState p H (r 11) 5#64 heap mid)) := by
  have low : r 2 - 800#64 - 16688#64 = r 2 - 17488#64 := by
    rw [BitVec.sub_sub]
    rfl
  unfold CheckWitness.Checked CheckWitness.touched CheckWitness.ranges at checked
  rw [q2, q10, q12, low] at checked
  exact checked

/-- The function tests the activation height. -/
private theorem wanted {h s : Nat} (one : h < 2 ^ 31) (two : s < 2 ^ 31) :
    ((if (BitVec.ofNat 64 h).toInt <
      (((BitVec.ofNat 64 s).setWidth 32).signExtend 64).toInt then 1#64 else 0#64) ^^^ 1#64) &&&
        1#64 ≠ 0#64 ↔ s ≤ h := by
  rw [narrow_ofNat, signed_small two, toInt_small (by omega), toInt_small (by omega)]
  split
  · exact ⟨fun no => absurd (by decide) no, fun _ => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => by decide⟩

set_option maxRecDepth 65536 in
/-- The function calls the witness check and returns if it fails. -/
theorem witness (site : Site p H P a rest b r m) (cover : CheckWitness.Cover p lib H)
    (hasher : Linked p hasherImage m) (room : ∃ k, H.room m (k + (c + checkCost b)))
    (stage : Stage p lib H cell n c r m u heap) (u14 : u 14 = BitVec.ofNat 64 rest.length)
    (u15 : u 15 = a)
    (bad : ¬b.WitnessMalleationChecked P.scriptFlags.segwitHeight rest.length → ∀ u mid,
      Halted p lib H cell 0 0#64 r mid u mid → Flag p H (r 10 + 105#64) (Committed b) mid →
      Since H [] (touched r) (c + checkCost b) m mid → RejectedState p H (r 11) 5#64 m mid →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 330#64, u, mid⟩ post)
    (good : b.WitnessMalleationChecked P.scriptFlags.segwitHeight rest.length → ∀ u mid,
      Closing p lib H cell 0 r mid u mid → u 18 = r 10 → Site p H P a rest b r mid →
      Since H [] (touched r) (c + checkCost b) m mid →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 742#64, u, mid⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 714#64, u, heap⟩ post := by
  have params := (site.manager.frozen stage.later).params
  have ⟨⟨shown2, fixed2⟩, bip34, csv, segwit, small⟩ := params
  have ⟨u2, u8, u9, u18, u19, u20, u21, kept⟩ := stage.regs
  have low := site.low
  have code := stage.saved.code
  have host := stage.saved.host
  have still := host.keep
  have hasher' := hasher.frozen stage.later
  have space := stage.step.left room
  have code' := code .contextualCheckBlock
  rv_run code' 736
  have asks := wanted low small.2.2
  have old : Later p heap heap := .refl
  rv_heap (leads_checkWitness (segwit := P.scriptFlags.segwitHeight) (height := rest.length)
    (b := b) (cell := cell) host code hasher' cover
    (inner site stage ?_ ?_ ?_ ?_ ?_)) with q mid same keeps checked
  obtain ⟨step, flag, checked⟩ := outcome (r := r) (by rv_fact) (by rv_fact) (by rv_fact) checked
  have stack := site.stack
  have stackTaken := stage.step.owned site.stackTaken
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, _, _, _⟩ := stage.saved.host
  have saved := stage.saved.copied host code (step.copy (taken_part stackTaken
    (show Part (r 2 - 120#64, 120) _ by region)) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(site.flagGap.mono (by region)).symm, (site.stateGap.mono (by region)).symm,
        by region⟩)) (fixed_copy old guardFixed)
  have total : Since H [] (touched r) (c + checkCost b) m mid := by
    refine Since.trans (stage.step.parts fun q mem => ⟨q, .tail _ mem, .refl⟩) step (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.inl ⟨_, .inl rfl, .refl⟩, .inl ⟨_, .inr (.inl rfl), .refl⟩,
      .inl ⟨(r 2 - 17488#64, 17488), by simp, by region⟩⟩
  have code' := code .contextualCheckBlock
  rcases checked with ⟨rule, q10, fresh⟩ | ⟨rule, q10, rejected⟩
  · rv_run code' 742
    refine good rule _ mid ⟨saved, ?_, ?_, ?_, ?_, ?_, .refl, .refl, fresh⟩ ?_
      (site.later (stage.later.trans old) total flag fresh) total
    case refine_5 => rv_keeps
    all_goals rv_fact
  · rv_run code' 330
    rv_run code' 330
    refine bad rule _ mid ⟨saved, ?_, ?_, ?_, ?_, .refl, .refl⟩ flag total
      (rejected.before stage.step)
    case refine_4 => rv_keeps
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
