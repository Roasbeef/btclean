import BtcLean.Impl.ISA.RV64.Chain.TxEnd
import BtcLean.Impl.ISA.X86.Chain.CheckWitness
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Closing
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Frame

/-!
  # The call of CheckWitnessMalleation in ContextualCheckBlock of Core on x86-64

  Checked claims:
  * `witness`: the function rejects exactly the blocks with a wrong witness commitment.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch Flag FreshState Later RejectedState Since changes_copy
  taken_part)
open BtcLean.Impl.ISA.RV64.Chain.CheckWitness (Committed)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CheckWitness (WitnessCover checkCost)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs a n : Word}
  {m heap : Memory} {r u : Nat → Word} {g : Flags} {b : BtcLean.Block} {P : ChainParams}
  {rest : Branch} {c : Nat} {post : State → Prop}

/-- The ranges that the function may change. -/
abbrev touched (r : Nat → Word) : List (Word × Nat) := (r 7 + 105#64, 1) :: ranges r

/-- What the caller provides survives the work of the function. -/
theorem Site.later (site : Site p H P a rest b r m) (later : Later (user p) m heap)
    (step : Since H [] (touched r) c m heap) (back : readLE heap (r 4) 8 = readLE m (r 4) 8)
    (flag : Flag (user p) H (r 7 + 105#64) (Committed b) heap)
    (fresh : FreshState (user p) H (r 6) heap) : Site p H P a rest b r heap :=
  { site with
    link := back ▸ site.link
    stackTaken := step.owned site.stackTaken
    header := site.header.frozen later
    txs := site.txs.frozen later
    flag := flag
    manager := site.manager.frozen later
    branch := site.branch.frozen later
    state := fresh
    finality := site.finality.frozen later
    height := site.height.frozen later
    body := site.body.frozen later
    texts := site.texts.frozen later
    formats := site.formats.frozen later }

/-- The flag is valid after steps in the ranges of the function. -/
theorem Site.valid (site : Site p H P a rest b r m) (step : Since H [] (ranges r) c m heap) :
    Flag (user p) H (r 7 + 105#64) (Committed b) heap := by
  have copy := step.copy site.flag.taken
    (by simpa using ⟨site.flagState, site.flagGap.mono (.head (by decide))⟩)
  have same : readLE heap (r 7 + 105#64) 1 = readLE m (r 7 + 105#64) 1 := by x_fact
  exact ⟨site.flag.own, step.owned site.flag.taken, same ▸ site.flag.value⟩

/-- What the witness check needs. -/
private theorem inner (site : Site p H P a rest b r m) (step : Since H [] (ranges r) c m heap)
    (later : Later (user p) m heap) (fresh : FreshState (user p) H (r 6) heap) {q : Nat → Word}
    (link : Canonical (readLE heap (q 4) 8)) (df : Forward q) (q4 : q 4 = r 4 - 816#64)
    (q7 : q 7 = r 7) (q6 : (q 6).setWidth 8 ≠ 0#8 ↔ P.scriptFlags.segwitHeight ≤ rest.length)
    (q2 : q 2 = r 6) :
    CheckWitness.Site p H P.scriptFlags.segwitHeight rest.length b q heap := by
  have stack := site.stack
  have part : Part (r 4 - 17544#64, 16736) (r 4 - 17544#64, 17552) := .head (by decide)
  have low : r 4 - 816#64 - 16728#64 = r 4 - 17544#64 := by
    rw [BitVec.sub_sub]
    rfl
  constructor
  all_goals try simp only [q4, q7, q2, low]
  case link => exact q4 ▸ link
  case df => exact df
  case stack => region
  case top => region
  case stackTaken => exact taken_part (step.owned site.stackTaken) part
  case txs => exact site.txs.frozen later
  case flag => exact site.valid step
  case flagGap => exact site.flagGap.mono part
  case wanted => exact q6
  case state => exact fresh
  case stateGap => exact site.stateGap.mono part
  case flagState => exact site.flagState
  case texts => exact site.texts.frozen later
  case formats => exact site.formats.frozen later
  case few => exact site.few
  case spends => exact site.spends
  case short => exact site.short

/-- The ranges that the witness check may change. -/
private abbrev called (r : Nat → Word) : List (Word × Nat) :=
  [(r 7 + 105#64, 1), (r 6, 72), (r 4 - 17544#64, 16728)]

/-- The outcome of the witness check for the caller. -/
private theorem outcome {q w : Nat → Word} {mid : Memory} {segwit height : Nat}
    (q4 : q 4 = r 4 - 816#64) (q7 : q 7 = r 7) (q2 : q 2 = r 6)
    (checked : CheckWitness.Checked p H segwit height b q heap w mid) :
    Since H [] (called r) (checkCost b) heap mid ∧
      Flag (user p) H (r 7 + 105#64) (Committed b) mid ∧
      ((b.WitnessMalleationChecked segwit height ∧ w 0 = 1#64 ∧
          FreshState (user p) H (r 6) mid) ∨
        (¬b.WitnessMalleationChecked segwit height ∧ w 0 = 0#64 ∧
          RejectedState (user p) H (r 6) 5#64 heap mid)) := by
  have low : r 4 - 816#64 - 16728#64 = r 4 - 17544#64 := by
    rw [BitVec.sub_sub]
    rfl
  unfold CheckWitness.Checked CheckWitness.touched CheckWitness.ranges at checked
  rw [q4, q7, q2, low] at checked
  exact checked

/-- A byte in a register. -/
private theorem clip_eight (x : BitVec 8) : (x.setWidth 64 : Word).setWidth 8 = x := by
  simp

/-- The function tests the activation height. -/
private theorem wanted {h s : Nat} (one : h < 2 ^ 31) (two : s < 2 ^ 31) :
    (if ((BitVec.ofNat 64 s).setWidth 32).toInt ≤ ((BitVec.ofNat 64 h).setWidth 32).toInt then 1#8
      else 0#8) ≠ 0#8 ↔ s ≤ h := by
  rw [narrow_ofNat, narrow_ofNat, toInt_small32 one, toInt_small32 two]
  split
  · exact ⟨fun _ => by omega, fun _ => by decide⟩
  · exact ⟨fun no => absurd rfl no, fun _ => by omega⟩

set_option maxRecDepth 65536 in
/-- The function calls the witness check and returns if it fails. -/
theorem witness (site : Site p H P a rest b r m) (host : Host p lib fs)
    (cover : WitnessCover p lib H) (hasher : Linked p hasherImage m)
    (room : ∃ k, H.room m (k + (c + checkCost b))) (stage : Stage p H fs n c r m u heap)
    (u2 : u 2 = BitVec.ofNat 64 rest.length) (u0 : u 0 = a)
    (bad : ¬b.WitnessMalleationChecked P.scriptFlags.segwitHeight rest.length → ∀ u g mid,
      Halted p H fs 0 0#64 r mid u mid → Flag (user p) H (r 7 + 105#64) (Committed b) mid →
      Since H [] (touched r) (c + checkCost b) m mid →
      RejectedState (user p) H (r 6) 5#64 m mid →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 395#64, u, g, mid, fs⟩ post)
    (good : b.WitnessMalleationChecked P.scriptFlags.segwitHeight rest.length → ∀ u g mid,
      Closing p H fs 0 r mid u mid → u 12 = r 7 → readLE mid (r 4 - 800#64) 1 = 1#64 →
      Site p H P a rest b r mid → Since H [] (touched r) (c + checkCost b) m mid →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 669#64, u, g, mid, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 634#64, u, g, heap, fs⟩ post := by
  have params := (site.manager.frozen stage.later).params
  have ⟨heights, bip34, csv, segwit, small⟩ := params
  have ⟨shown2, fixed2⟩ := heights.user
  have ⟨u3, u4, u5, u12, df⟩ := stage.regs
  have low := site.low
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  have code := stage.saved.code
  have space := stage.step.left room
  have code' := code .contextualCheckBlock
  have old : Later (user p) heap heap := .refl
  x_run code'
  have asks := wanted (h := rest.length) (s := P.scriptFlags.segwitHeight) low small.2.2
  refine leads_pause (known := fun fin => Changes [(r 4 - 816#64, 8)] heap fin ∧
    Linked p CoreBlockAMD64.image fin ∧ Later (user p) heap fin ∧
    readLE fin (r 4 - 816#64) 8 = 4318945#64)
    ⟨by region, by assumption, by assumption, by x_fact⟩ ?_
  clear code code' old
  rintro low' ⟨stores, code, old, ret⟩
  have ⟨step0, fresh0⟩ := stage.store site.stackTaken site.stateGap stores
    (by simpa using by region)
  have saved0 := stage.saved.copied host old (changes_copy stores (by simpa using by region))
  have space := step0.left room
  have hasher' := (hasher.frozen stage.later).frozen old
  clear stores
  x_heap (leads_checkWitness (segwit := P.scriptFlags.segwitHeight) (height := rest.length)
    (b := b) host code hasher' cover
    (inner site step0 (stage.later.trans old) fresh0 (by x_side) (by x_fact) (by x_fact)
      (by x_fact) (by x_fact; rw [clip_eight]; exact asks) (by x_fact))) with q mid same keeps
    checked
  obtain ⟨step, flag, checked⟩ := outcome (r := r) (by x_fact) (by x_fact) (by x_fact)
    checked
  have stackTaken := step0.owned site.stackTaken
  have saved := saved0.copied host same (step.copy (taken_part stackTaken
    (show Part (r 4 - 64#64, 72) _ by region)) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(site.flagGap.mono (by region)).symm, (site.stateGap.mono (by region)).symm,
        by region⟩))
  have total : Since H [] (touched r) (c + checkCost b) m mid := by
    refine Since.trans (step0.parts fun q mem => ⟨q, .tail _ mem, .refl⟩) step (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.inl ⟨_, .inl rfl, .refl⟩, .inl ⟨_, .inr (.inl rfl), .refl⟩,
      .inl ⟨(r 4 - 17544#64, 17544), by simp, by region⟩⟩
  have taken := step.owned stackTaken
  have kept {fin : Memory} (stores : Changes [(r 4 - 800#64, 1)] mid fin)
      (still : Later (user p) mid fin) : Since H [] [(r 4 - 800#64, 1)] 0 mid fin ∧
        InsertSaved p fs r m fin ∧ Flag (user p) H (r 7 + 105#64) (Committed b) fin := by
    have last : Since H [] [(r 4 - 800#64, 1)] 0 mid fin :=
      .changes stores (by simpa using taken_part taken (by region))
    refine ⟨last, saved.copied host still (changes_copy stores (by simpa using by region)),
      flag.own, last.owned flag.taken, ?_⟩
    have copy := last.copy flag.taken (by simpa using site.flagGap.mono (by region))
    have same : readLE fin (r 7 + 105#64) 1 = readLE mid (r 7 + 105#64) 1 := by x_fact
    exact same ▸ flag.value
  have inside : (∃ q ∈ touched r, Part (r 4 - 800#64, 1) q) ∨
      RV64.Chain.Unused H m (r 4 - 800#64, 1) :=
    .inl ⟨(r 4 - 17544#64, 17544), by simp, by region⟩
  have base : Later (user p) m mid := stage.later.trans old
  clear old
  have old : Later (user p) mid mid := .refl
  have code' := code .contextualCheckBlock
  rcases checked with ⟨rule, q0, fresh⟩ | ⟨rule, q0, rejected⟩
  · x_run code' 669
    refine leads_pause (known := fun fin => Changes [(r 4 - 800#64, 1)] mid fin ∧
      Later (user p) mid fin ∧ Later (user p) m fin ∧ readLE fin (r 4 - 800#64) 1 = 1#64)
      ⟨by region, by assumption, by assumption, by x_fact; rfl⟩ ?_
    rintro fin ⟨stores, still, all, one⟩
    have ⟨last, saved', flag'⟩ := kept stores still
    have total' := total.trans (d := 0) last (by simp) (by simpa using inside)
    have fresh' := fresh.since last (by simpa using site.stateGap.mono (by region))
    refine good rule _ _ fin ⟨{ saved' with link := rfl }, ?_, ?_, ?_, .refl, .refl, fresh'⟩ ?_ one
      (site.later all total' saved'.link flag' fresh') total'
    all_goals x_fact
  · x_run code' 395
    x_run code' 395
    refine leads_pause (known := fun fin => Changes [(r 4 - 800#64, 1)] mid fin ∧
      Later (user p) mid fin) ⟨by region, by assumption⟩ ?_
    rintro fin ⟨stores, still⟩
    have ⟨last, saved', flag'⟩ := kept stores still
    have total' := total.trans (d := 0) last (by simp) (by simpa using inside)
    have rejected' := (rejected.after last (step.owned (step0.owned site.state.taken))
      (by simpa using site.stateGap.mono (by region)) (by simp)).before step0
    refine bad rule _ _ fin ⟨{ saved' with link := rfl }, ?_, ?_, ?_, .refl, .refl⟩ flag' total'
      rejected'
    all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
