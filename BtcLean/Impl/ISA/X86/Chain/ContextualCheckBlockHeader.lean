import BtcLean.Impl.ISA.RV64.Chain.ContextualCheckBlockHeader
import BtcLean.Impl.ISA.X86.Chain.ContextHeader.Enter
import BtcLean.Impl.ISA.X86.Chain.ContextHeader.Median
import BtcLean.Impl.ISA.X86.Chain.ContextHeader.RejectBits
import BtcLean.Impl.ISA.X86.Chain.ContextHeader.RejectTimes
import BtcLean.Impl.ISA.X86.Chain.ContextHeader.RejectVersion
import BtcLean.Impl.ISA.X86.Chain.ContextHeader.Version
import BtcLean.Impl.ISA.X86.Chain.ContextHeader.Warp

/-!
  # ContextualCheckBlockHeader in Core on x86-64

  `ContextualCheckBlockHeader` checks a header against the branch below it: the
  difficulty bits, the median time, the time warp rule and the version. It also
  compares the time with the clock. A failure is recorded in the state.

  Checked claims:
  * `leads_contextualCheckBlockHeader`: the function returns true only if the
    rules hold and the header is not too far ahead of a reading of the clock.
    Otherwise it returns false, and the state names one of these failures.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch FreshState RejectedState ShortState Since
  ContextRules ContextOutcome contextRules_iff)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open ContextHeader
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {fs a code : Word} {x last : BlockHeader} {rest : Branch} {m heap : Memory}
  {r u : Nat → Word} {f g : Flags} {shows : Nat → Prop} {n : Word}

/-- The result of the call. -/
private abbrev Checked (H : Heap (UserData p)) (P : HeaderChainParams) (x last : BlockHeader)
    (rest : Branch) (shows : Nat → Prop) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) :
    State → Prop :=
  Handed H ⟨coreAMD64ContextualCheckBlockHeaderBase, r, f, m, fs⟩
    [(r 6, 72), (r 4 - 17208#64, 17208)] fun q heap =>
      Since H [] [(r 6, 72), (r 4 - 17208#64, 17208)] 10 m heap ∧
        ContextOutcome P shows (last :: rest.headers) x (FreshState (user p) H (r 6) heap)
          (fun code => RejectedState (user p) H (r 6) code m heap ∧ ShortState (r 6) heap) (q 0)

/-- The function returns false. -/
private theorem reject (host : Host p lib fs) (site : Site p H P a x last rest r m)
    (changed : Changes [(r 4 - 17208#64, 17208)] m heap)
    (run : Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + n, u, g, heap, fs⟩
      (Reached (coreAMD64ContextualCheckBlockHeaderBase + 744#64) fs
        (Refused p fs H r m code heap)))
    (why : ∀ fresh refused, refused code →
      ContextOutcome P shows (last :: rest.headers) x fresh refused 0#64) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + n, u, g, heap, fs⟩
      (Checked H P x last rest shows r f m fs) := by
  refine run.bind ?_
  rintro ⟨_, v, _, out, _⟩ ⟨rfl, rfl, frame, v0, since, rejected, short⟩
  have stack := site.stack
  have step : Since H [] [(r 4 - 17208#64, 17208)] 0 m heap :=
    .changes changed (by simpa using site.stackTaken.head 17208 (by decide))
  have all : Since H [] [(r 6, 72), (r 4 - 17208#64, 17208)] 10 m out := by
    refine (step.parts (by simpa using .inr .refl)).trans since (by simp) ?_ |>.less (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq]
    exact ⟨.inl (.inl .refl), .inl (.inr (by region))⟩
  refine leave host frame stack site.top site.link v0 fun q f q0 top kept df => ?_
  refine handed_back rfl top kept df all.keeps ⟨all, ?_⟩
  rw [q0]
  exact why _ _ ⟨rejected.before step, short⟩

/-- The function returns true. -/
private theorem accept (host : Host p lib fs) (site : Site p H P a x last rest r m)
    (changed : Changes [(r 4 - 17208#64, 17208)] m heap) (frame : Frame p fs r m u heap)
    (u0 : u 0 = 1#64) (rules : ContextRules P (last :: rest.headers) x) {now : Nat}
    (reading : shows now) (early : futureTimeRule.Holds (now, x)) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 744#64, u, g, heap, fs⟩
      (Checked H P x last rest shows r f m fs) := by
  have step : Since H [] [(r 4 - 17208#64, 17208)] 0 m heap :=
    .changes changed (by simpa using site.stackTaken.head 17208 (by decide))
  have all : Since H [] [(r 6, 72), (r 4 - 17208#64, 17208)] 10 m heap :=
    (step.parts (by simpa using .inr .refl)).less (by decide)
  refine leave host frame site.stack site.top site.link u0 fun q f q0 top kept df => ?_
  exact handed_back rfl top kept df all.keeps ⟨all, .inl ⟨q0,
    site.state.since step (by simpa using site.stateGap.mono (.head (by decide))), rules, now,
    reading, early⟩⟩

/-- `ContextualCheckBlockHeader` checks the header RDI on top of the branch with the
tip R8. -/
theorem leads_contextualCheckBlockHeader (host : Host p lib fs) (code : HeaderCode p m)
    (cover : Cover p lib H shows) (site : Site p H P a x last rest r m)
    (room : ∃ k, H.room m (k + 10)) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64ContextualCheckBlockHeaderBase, r, f, m, fs⟩
        [(r 6, 72), (r 4 - 17208#64, 17208)] fun q heap =>
          Since H [] [(r 6, 72), (r 4 - 17208#64, 17208)] 10 m heap ∧
            ContextOutcome P shows (last :: rest.headers) x (FreshState (user p) H (r 6) heap)
              (fun code => RejectedState (user p) H (r 6) code m heap ∧ ShortState (r 6) heap)
              (q 0)) := by
  have rules := contextRules_iff P last x rest.headers
  rw [show rest.headers.length = rest.length from List.length_map _] at rules
  have left {heap : Memory} (changed : Changes [(r 4 - 17208#64, 17208)] m heap) :
      ∃ k, H.room heap (k + 10) := by
    have step : Since H [] [(r 4 - 17208#64, 17208)] 0 m heap :=
      .changes changed (by simpa using site.stackTaken.head 17208 (by decide))
    exact room.imp fun k all => step.room _ all
  refine (leads_bits host code site).bind ?_
  rintro ⟨_, u, _, h1, _⟩ (⟨bits, rfl, rfl, busy, here, changed, later⟩ |
    ⟨bad, rfl, rfl, busy, here, changed, _⟩)
  swap
  · exact reject host site changed (leads_rejectBits host cover here busy.toFrame busy.u3
      (left changed)) fun _ _ done => .inr (.inl ⟨rfl, done, fun all => bad (rules.mp all).1⟩)
  dsimp only at busy here changed later
  refine (leads_median host site busy changed later).bind ?_
  rintro ⟨_, u, _, h1, _⟩ (⟨median, rfl, rfl, busy, here, changed, later⟩ |
    ⟨bad, rfl, rfl, busy, here, changed, _⟩)
  swap
  · exact reject host site changed (leads_rejectOld host cover here busy.toFrame busy.u3
      (left changed)) fun _ _ done => .inr (.inl ⟨rfl, done, fun all => bad (rules.mp all).2.1⟩)
  dsimp only at busy here changed later
  refine (leads_warp site busy changed later).bind ?_
  rintro ⟨_, u, _, h1, _⟩ (⟨warp, rfl, rfl, busy, here, changed, later⟩ |
    ⟨bad, rfl, rfl, busy, here, changed, _⟩)
  swap
  · exact reject host site changed (leads_rejectWarp host cover here busy.toFrame busy.u3
      (left changed)) fun _ _ done => .inr (.inl ⟨rfl, done, fun all => bad (rules.mp all).2.2.1⟩)
  dsimp only at busy here changed later
  refine (leads_clock host cover site busy changed later).bind ?_
  rintro ⟨_, u, _, h1, _⟩ ⟨now, reading, ⟨early, rfl, rfl, busy, here, changed, later⟩ |
    ⟨bad, rfl, rfl, busy, here, changed, _⟩⟩
  swap
  · exact reject host site changed (leads_rejectNew host cover here busy.toFrame busy.u3
      (left changed)) fun _ _ done => .inr (.inr ⟨rfl, done, now, reading, bad⟩)
  dsimp only at busy here changed later
  refine (leads_version (ctx := HeaderContext.onTop (last :: rest.headers) x) site busy changed
    later rfl (by simp [HeaderContext.onTop])).bind ?_
  rintro ⟨_, u, _, h1, _⟩ (⟨version, ⟨rfl, rfl, busy, here, changed, later⟩, u0⟩ |
    ⟨bad, rfl, rfl, busy, here, changed, _⟩)
  swap
  · exact reject host site changed (leads_rejectVersion host cover here busy.toFrame busy.u3
      busy.u15 (left changed)) fun _ _ done => .inr (.inl ⟨rfl, done,
        fun all => bad (rules.mp all).2.2.2⟩)
  exact accept host site changed busy.toFrame u0 (rules.mpr ⟨bits, median, warp, version⟩)
    reading early

end BtcLean.Impl.ISA.X86.Chain
