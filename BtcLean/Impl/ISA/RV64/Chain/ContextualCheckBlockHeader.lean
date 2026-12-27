import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Enter
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Median
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.RejectBits
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.RejectTimes
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.RejectVersion
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Version
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Warp

/-!
  # ContextualCheckBlockHeader in Core on RV64

  `ContextualCheckBlockHeader` checks a header against the branch below it: the
  difficulty bits, the median time, the time warp rule and the version. It also
  compares the time with the clock. A failure is recorded in the state.

  Checked claims:
  * `contextRules_iff`: the rules of the specification in the order of the code.
  * `leads_contextualCheckBlockHeader`: the function returns true only if the
    rules hold and the header is not too far ahead of a reading of the clock.
    Otherwise it returns false, and the state names one of these failures.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open ContextHeader
open Wide

/-- The rules for the header `x` on top of the headers `previous` that depend on the
chain and not on the clock. -/
def ContextRules (P : HeaderChainParams) (previous : List BlockHeader) (x : BlockHeader) : Prop :=
  (HeaderContext.chainRule P.requiredBits P.version).Holds (HeaderContext.onTop previous x) ∧
    (HeaderContext.timewarpRule P.pow).Holds (HeaderContext.onTop previous x)

/-- The outcome `v` of the check. The state is as before, or it is refused with a
code. The clock may show the seconds that satisfy `shows`. -/
def ContextOutcome (P : HeaderChainParams) (shows : Nat → Prop) (previous : List BlockHeader)
    (x : BlockHeader) (fresh : Prop) (refused : Word → Prop) (v : Word) : Prop :=
  (v = 1#64 ∧ fresh ∧ ContextRules P previous x ∧
      ∃ now, shows now ∧ futureTimeRule.Holds (now, x)) ∨
    (v = 0#64 ∧ refused 4#64 ∧ ¬ContextRules P previous x) ∨
    (v = 0#64 ∧ refused 8#64 ∧ ∃ now, shows now ∧ ¬futureTimeRule.Holds (now, x))

/-- The rules in the order of the code. -/
theorem contextRules_iff (P : HeaderChainParams) (last x : BlockHeader)
    (older : List BlockHeader) :
    ContextRules P (last :: older) x ↔
      P.pow.getNextWorkRequired older.length (last :: older) x.time = some x.bits ∧
        medianTimePast (last :: older) < x.time.toNat ∧
        Fresh P (older.length + 1) last x ∧
        P.version.versionRule.Holds (HeaderContext.onTop (last :: older) x) := by
  have bits := P.bitsRule_requiredBits_holds_iff (HeaderContext.onTop (last :: older) x)
  simp only [HeaderContext.bitsRule, Rule.ofDecidable, PowParams.requiredBitsRule,
    HeaderContext.toDifficultyContext, HeaderContext.onTop, List.length_cons,
    Nat.add_sub_cancel] at bits
  rw [ContextRules, HeaderContext.chainRule_holds_iff]
  simp only [HeaderContext.onTop, List.length_cons, HeaderContext.timewarpRule, Rule.ofDecidable,
    List.head?_cons, Option.mem_some_iff, forall_eq', Fresh]
  rw [bits]
  tauto

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {cell a code : Word} {x last : BlockHeader} {rest : Branch} {m heap : Memory}
  {r u : Nat → Word} {shows : Nat → Prop} {n : Word}

/-- The result of the call. -/
private abbrev Checked (p : Permissions) (H : Heap (Data p)) (P : HeaderChainParams)
    (x last : BlockHeader) (rest : Branch) (shows : Nat → Prop) (r : Nat → Word) (m : Memory) :
    State → Prop :=
  Handed H ⟨coreRV64ContextualCheckBlockHeaderBase, r, m⟩ [(r 11, 72), (r 2 - 17248#64, 17248)]
    fun q heap => Since H [] [(r 11, 72), (r 2 - 17248#64, 17248)] 10 m heap ∧
      ContextOutcome P shows (last :: rest.headers) x (FreshState p H (r 11) heap)
        (fun code => RejectedState p H (r 11) code m heap ∧ ShortState (r 11) heap) (q 10)

/-- The function returns false. -/
private theorem reject (site : Site p H P a x last rest r m)
    (changed : Changes [(r 2 - 17248#64, 17248)] m heap)
    (run : Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + n, u, heap⟩
      (Reached (coreRV64ContextualCheckBlockHeaderBase + 536#64)
        (Refused p lib H cell r code heap)))
    (why : ∀ fresh refused, refused code →
      ContextOutcome P shows (last :: rest.headers) x fresh refused 0#64) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + n, u, heap⟩
      (Checked p H P x last rest shows r m) := by
  refine run.bind ?_
  rintro ⟨_, v, out⟩ ⟨rfl, frame, v8, since, rejected, short⟩
  have stack := site.stack
  have step : Since H [] [(r 2 - 17248#64, 17248)] 0 m heap :=
    .changes changed (by simpa using site.stackTaken)
  have all : Since H [] [(r 11, 72), (r 2 - 17248#64, 17248)] 10 m out := by
    refine (step.parts (by simpa using .inr .refl)).trans since (by simp) ?_ |>.less (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq]
    exact ⟨.inl (.inl .refl), .inl (.inr (by region))⟩
  refine leave frame stack v8 fun q q10 top kept => ?_
  refine handed_back site.link rfl top kept all.keeps ⟨all, ?_⟩
  rw [q10]
  exact why _ _ ⟨rejected.before step, short⟩

/-- The function returns true. -/
private theorem accept (site : Site p H P a x last rest r m)
    (changed : Changes [(r 2 - 17248#64, 17248)] m heap) (frame : Frame p lib cell r u heap)
    (u8 : u 8 = 1#64) (rules : ContextRules P (last :: rest.headers) x) {now : Nat}
    (reading : shows now) (early : futureTimeRule.Holds (now, x)) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 536#64, u, heap⟩
      (Checked p H P x last rest shows r m) := by
  have step : Since H [] [(r 2 - 17248#64, 17248)] 0 m heap :=
    .changes changed (by simpa using site.stackTaken)
  have all : Since H [] [(r 11, 72), (r 2 - 17248#64, 17248)] 10 m heap :=
    (step.parts (by simpa using .inr .refl)).less (by decide)
  refine leave frame site.stack u8 fun q q10 top kept => ?_
  exact handed_back site.link rfl top kept all.keeps ⟨all, .inl ⟨q10,
    site.state.since step (by simpa using site.stateGap), rules, now, reading, early⟩⟩

/-- `ContextualCheckBlockHeader` checks the header A0 on top of the branch with the
tip A4. -/
theorem leads_contextualCheckBlockHeader (host : Host p lib cell m) (code : HeaderCode p m)
    (cover : Cover p lib H shows) (site : Site p H P a x last rest r m)
    (room : ∃ k, H.room m (k + 10)) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase, r, m⟩
      (Handed H ⟨coreRV64ContextualCheckBlockHeaderBase, r, m⟩
        [(r 11, 72), (r 2 - 17248#64, 17248)] fun q heap =>
          Since H [] [(r 11, 72), (r 2 - 17248#64, 17248)] 10 m heap ∧
            ContextOutcome P shows (last :: rest.headers) x (FreshState p H (r 11) heap)
              (fun code => RejectedState p H (r 11) code m heap ∧ ShortState (r 11) heap)
              (q 10)) := by
  have rules := contextRules_iff P last x rest.headers
  rw [show rest.headers.length = rest.length from List.length_map _] at rules
  have left {heap : Memory} (changed : Changes [(r 2 - 17248#64, 17248)] m heap) :
      ∃ k, H.room heap (k + 10) := by
    have step : Since H [] [(r 2 - 17248#64, 17248)] 0 m heap :=
      .changes changed (by simpa using site.stackTaken)
    exact room.imp fun k all => step.room _ all
  refine (leads_bits host code site).bind ?_
  rintro ⟨_, u, h1⟩ (⟨bits, rfl, busy, here, changed, later⟩ | ⟨bad, rfl, busy, here, changed, _⟩)
  swap
  · exact reject site changed (leads_rejectBits cover here busy.toFrame busy.u18 (left changed))
      fun _ _ done => .inr (.inl ⟨rfl, done, fun all => bad (rules.mp all).1⟩)
  dsimp only at busy here changed later
  refine (leads_median cover.moves site busy changed later).bind ?_
  rintro ⟨_, u, h1⟩ (⟨median, ⟨rfl, busy, here, changed, later⟩, u22⟩ |
    ⟨bad, ⟨rfl, busy, here, changed, _⟩, u22⟩)
  swap
  · exact reject site changed (leads_rejectOld cover here busy.toFrame busy.u18 u22 (left changed))
      fun _ _ done => .inr (.inl ⟨rfl, done, fun all => bad (rules.mp all).2.1⟩)
  dsimp only at busy here changed later u22
  refine (leads_warp site busy u22 changed later).bind ?_
  rintro ⟨_, u, h1⟩ (⟨warp, ⟨rfl, busy, here, changed, later⟩, u22, u8⟩ |
    ⟨bad, ⟨rfl, busy, here, changed, _⟩, u22⟩)
  swap
  · exact reject site changed (leads_rejectWarp cover here busy.toFrame busy.u18 u22 (left changed))
      fun _ _ done => .inr (.inl ⟨rfl, done, fun all => bad (rules.mp all).2.2.1⟩)
  dsimp only at busy here changed later u22 u8
  refine (leads_clock cover site busy u22 u8 changed later).bind ?_
  rintro ⟨_, u, h1⟩ ⟨now, reading, ⟨early, ⟨rfl, busy, here, changed, later⟩, u22⟩ |
    ⟨bad, ⟨rfl, busy, here, changed, _⟩, u22⟩⟩
  swap
  · exact reject site changed (leads_rejectNew cover here busy.toFrame busy.u18 u22 (left changed))
      fun _ _ done => .inr (.inr ⟨rfl, done, now, reading, bad⟩)
  dsimp only at busy here changed later u22
  refine (leads_version (ctx := HeaderContext.onTop (last :: rest.headers) x) site busy u22 changed
    later rfl (by simp [HeaderContext.onTop])).bind ?_
  rintro ⟨_, u, h1⟩ (⟨version, ⟨rfl, busy, here, changed, later⟩, u8⟩ |
    ⟨bad, ⟨rfl, busy, here, changed, _⟩, u22⟩)
  swap
  · exact reject site changed (leads_rejectVersion cover here busy.toFrame busy.u18 busy.u19 u22
      (left changed)) fun _ _ done => .inr (.inl ⟨rfl, done, fun all => bad (rules.mp all).2.2.2⟩)
  exact accept site changed busy.toFrame u8 (rules.mpr ⟨bits, median, warp, version⟩) reading early

end BtcLean.Impl.ISA.RV64.Chain
