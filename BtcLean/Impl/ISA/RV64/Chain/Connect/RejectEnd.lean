import BtcLean.Impl.ISA.RV64.Chain.Connect.CleanRest
import BtcLean.Impl.ISA.RV64.Chain.Connect.Outcomes
import BtcLean.Impl.ISA.RV64.Chain.Reject
import BtcLean.Impl.ISA.RV64.Chain.TxEnd

/-!
# The end of a rejection of `ConnectBlock`

A rejection builds a reason and a message in the frame and calls `ValidationState::Invalid` with
them. It returns their blocks and jumps to the end of the function, which returns false.

Checked claims:

* `connectDesk`: the places of a rejection.
* `connectDesk_places`: they are places that the function may change after its loop.
* `connectDesk_early`: and before its loop.
* `Recorded.quiet`: a step elsewhere keeps the rejection.
* `rejectEnd`: from the end of the function the call returns false with the rejected state.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell n c a b : Word} {pow : Consensus.PowParams}
  {s : ChainState} {block : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch}
  {t : FlagTree} {F F' G R T : List (Word × Nat)} {coins : UtxoSet} {spent len total cost d : Nat}
  {m m1 mid heap out : Memory} {o : RunOwn} {x : Option Hash256} {st code : Word} {sp : Word}
  {ts : List Text} {site : ConnectSite B K r pow s block e rest n c t F m}

/-- The ranges that a rejection with the strings at `a` and `b` changes. -/
abbrev rejectRanges (r : Nat → Word) (a b : Word) : List (Word × Nat) :=
  [(r 2 - 3120#64 - 4272#64, 4272), (a, 32), (b, 32), (r 12, 72), (r 2 - 3080#64, 8)]

/-- The places of a rejection. The strings are objects of the frame. -/
theorem connectDesk (site : ConnectSite B K r pow s block e rest n c t F m) {v : CoinView p H}
    (over : HandingOver v (connectStack r :: (K.ranges ++ connectOutside r n)) (r 14) coins F m
      spent F' G heap)
    (one : Part (a, 32) (r 2 - 2152#64, 2032)) (two : Part (b, 32) (r 2 - 2152#64, 2032))
    (ownOne : Owned p.readable p.writable 8 (a, 32))
    (ownTwo : Owned p.readable p.writable 8 (b, 32)) (slots : Apart (a, 32) (b, 32))
    (state : Owned p.readable p.writable 8 (r 12, 72)) :
    Desk p H (rejectRanges r a b) (r 2 - 3120#64) (r 12) a b heap := by
  have stack := site.stack
  have mine := over.mine _ (.head _)
  have low : Part (r 2 - 3120#64 - 4272#64, 4272) (connectStack r) := by region
  have inA : Part (a, 32) (connectStack r) := one.trans (by region)
  have inB : Part (b, 32) (connectStack r) := two.trans (by region)
  have mark : (r 12, 72) ∈ connectStack r :: (K.ranges ++ connectOutside r n) :=
    .tail _ (List.mem_append_right _ verdict_outside)
  have away : Apart (r 12, 72) (connectStack r) := (site.gaps _ verdict_outside).1
  exact
    { stack := by region
      stackTaken := taken_part mine low
      stackIn := ⟨_, .head _, .refl⟩
      one := ownOne
      oneTaken := taken_part mine inA
      oneIn := ⟨_, .tail _ (.head _), .refl⟩
      two := ownTwo
      twoTaken := taken_part mine inB
      twoIn := ⟨_, .tail _ (.tail _ (.head _)), .refl⟩
      state := state
      stateTaken := over.mine _ mark
      stateIn := ⟨_, .tail _ (.tail _ (.tail _ (.head _))), .refl⟩
      oneGap := (show Apart (r 2 - 3120#64 - 4272#64, 4272) (r 2 - 2152#64, 2032) by
        region).mono_right one
      twoGap := (show Apart (r 2 - 3120#64 - 4272#64, 4272) (r 2 - 2152#64, 2032) by
        region).mono_right two
      stateGap := (away.mono_right low).symm
      slots := slots
      stateOne := away.mono_right inA
      stateTwo := away.mono_right inB }

/-- The function may change these places after its loop. -/
theorem connectDesk_places (one : Part (a, 32) (r 2 - 2152#64, 2032))
    (two : Part (b, 32) (r 2 - 2152#64, 2032)) : ∀ q ∈ rejectRanges r a b, EndPlace r n q := by
  simp only [rejectRanges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨end_calls (by region), .inl (scratch_objects one), .inl (scratch_objects two),
    .inr ⟨_, verdict_outside, .refl⟩,
    .inl ⟨_, .tail _ (.head _), show Part (r 2 - 3080#64, 8) (r 2 - 3088#64, 16) by region⟩⟩

/-- A rejection before the loop may change these places. -/
theorem connectDesk_early (one : Part (a, 32) (r 2 - 2152#64, 2032))
    (two : Part (b, 32) (r 2 - 2152#64, 2032)) :
    ∀ q ∈ rejectRanges r a b, Early r (connectOutside r n) q := by
  simp only [rejectRanges, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  have local' {q : Word × Nat} (part : Part q (r 2 - 2152#64, 2032)) :
      Early r (connectOutside r n) q :=
    early_locals (part.trans (by region)) (.mono (by region) part)
  exact ⟨early_calls (by region), local' one, local' two, early_outside verdict_outside .refl,
    early_slots (by region)⟩

/-- A step elsewhere keeps the rejection. -/
theorem Recorded.quiet (h : Recorded p H R st code cost ts m1 heap)
    (step : Since H [] T d heap out) (inside : ∀ q ∈ T, ∃ z ∈ R, Part q z)
    (gap : ∀ t ∈ ts, ∀ q ∈ T, Apart q (t.at_, 32)) (taken : H.Owned m1 st 72)
    (away : ∀ q ∈ T, Apart q (st, 72)) : Recorded p H R st code (cost + d) ts m1 out := by
  obtain ⟨mode, result, u, v, u1, v1, texts⟩ := h
  have copy := step.copy (texts.step.owned taken) away
  have texts := texts.quiet step inside fun t mem q hit => by
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [v1]
      exact (away q hit).mono_right (part_slice (o := 40) (by decide))
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [u1]
      exact (away q hit).mono_right (part_slice (o := 8) (by decide))
    · exact gap t mem q hit
  exact ⟨by rv_fact, by rv_fact, u, v, u1, v1, texts⟩

/-- From the end of the function the call returns false, and the state is rejected. -/
theorem rejectEnd (tools : EarlyTools B lib m) (regs : CleanupRegs r u)
    (now : EndOpen site lib cell x coins spent F' o len heap)
    (value : readLE heap (r 2 - 3080#64) 8 = 0#64)
    (rejected : RejectedState p H (r 12) code m1 heap)
    (owned : ∀ g ∈ o.ranges, H.Owned m1 g.1 g.2)
    (caller : ∀ q ∈ connectStack r :: (K.ranges ++ connectOutside r n), H.Owned m1 q.1 q.2)
    (few : spent ≤ total) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 4054#64, u, heap⟩ (BlockRejected site total code) := by
  refine (endCleanup tools regs now value).mono ?_
  rintro out ⟨back, top, kept, result, handing, -, -, -, caches, -, gone, sizes, since⟩
  have over := now.memory.over
  have mark : (r 12, 72) ∈ connectStack r :: (K.ranges ++ connectOutside r n) :=
    .tail _ (List.mem_append_right _ verdict_outside)
  have away : Apart (r 12, 72) (connectStack r) := (site.gaps _ verdict_outside).1
  refine ⟨coins, F', m1, ⟨back, top, kept, result, caches, spent, few, handing⟩,
    rejected.after since (over.mine _ mark) (fun q mem => ?_)
      (fun q mem => ⟨(sizes q mem).2, owned q (sizes q mem).1⟩), caller⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact over.away _ mark q (List.mem_append_right _ (sizes q mem).1)
  · rw [List.mem_singleton] at mem
    exact mem ▸ away.symm.mono (show Part (cleanStack r) (connectStack r) by region)

end BtcLean.Impl.ISA.RV64.Chain
