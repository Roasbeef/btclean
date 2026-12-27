import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyFrame
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyOpen

/-!
# Calls in the second part of `ConnectBlock`

Between the comparison with the best block and the loop, a call changes only the stack below the
frame and local objects that the function does not need any more.

Checked claims:

* `EarlyHeld.turn`: the values survive code that changes other registers only.
* `EarlyOpen.spared`: everything that the function needs survives stores to other ranges.
* `EarlyOpen.returned`: it survives such a call.
* `EarlyOpen.asked`: the same for a call that may change the ranges of the view.
* `EarlyOpen.less`: a larger number of requests.
* `EarlyOpen.pointer`: the pointer to the manager keeps its value.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainState)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u w q : Nat → Word} {cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' G T : List (Word × Nat)} {x : Option Hash256} {y : Hash256} {spent : Nat}
  {m heap out : Memory} {site : ConnectSite B K r pow s b e rest n c t F m}

/-- The option to check the scripts is on. -/
def ScriptsOn (r : Nat → Word) (heap : Memory) : Prop := readLE heap (r 2 - 3000#64) 8 = 1#64

/-- There are no worker threads, the local variables have their values, and the function checks the
scripts. -/
def EarlyHeld (r : Nat → Word) (c : Word) (y : Hash256) (u : Nat → Word) (heap : Memory) : Prop :=
  u 21 = u 22 ∧ EarlyFrame r c y heap ∧ ScriptsOn r heap

/-- The values survive code that changes other registers only. -/
theorem EarlyHeld.turn (h : EarlyHeld r c y u heap) (one : w 21 = u 21) (two : w 22 = u 22) :
    EarlyHeld r c y w heap := ⟨one.trans (h.1.trans two.symm), h.2⟩

/-- A range that such a call may change. -/
def Loose (r : Nat → Word) (q : Word × Nat) : Prop :=
  Part q (r 2 - 1051696#64, 1048576) ∨ Part q (r 2 - 2072#64, 1952)

/-- Such a range is one that a step before the loop may change. -/
theorem Loose.early {q : Word × Nat} (h : Loose r q) : Early r [(n + 1696#64, 64)] q :=
  h.elim (fun part => early_calls (part.trans (.head (by decide))))
    fun part => early_locals (part.trans (by region)) (.mono (by region) part)

/-- It is apart from the variables. -/
theorem Loose.apart {q : Word × Nat} (h : Loose r q) :
    ∀ z ∈ (r 2 - 3000#64, 8) :: earlyFrame r, Apart q z := by
  rcases h with part | part
  · refine fun z mem => Apart.mono ?_ part
    revert z
    unfold earlyFrame
    rv_each ⟨by region, by region, by region, by region, by region⟩
  · refine fun z mem => Apart.mono ?_ part
    revert z
    unfold earlyFrame
    rv_each ⟨by region, by region, by region, by region, by region⟩

/-- A range that a step may change when it keeps the variables. -/
def Spare (r : Nat → Word) (n : Word) (q : Word × Nat) : Prop :=
  Early r [(n + 1696#64, 64)] q ∧ ∀ z ∈ (r 2 - 3000#64, 8) :: earlyFrame r, Apart q z

/-- A range that such a call may change is one of them. -/
theorem Loose.spare {q : Word × Nat} (h : Loose r q) : Spare r n q := ⟨h.early, h.apart⟩

/-- So are the slots for the script flags and for the queue of the workers. -/
theorem spare_options {q : Word × Nat} (part : Part q (r 2 - 3040#64, 16)) : Spare r n q := by
  refine ⟨early_locals (part.trans (by region)) (.mono (by region) part),
    fun z mem => Apart.mono ?_ part⟩
  revert z
  unfold earlyFrame
  rv_each ⟨by region, by region, by region, by region, by region⟩

/-- So are the slots and the objects up to the hash of the block, apart from the copy of the fourth
argument. -/
theorem spare_locals {q : Word × Nat} (part : Part q (r 2 - 2992#64, 888))
    (off : Apart q (r 2 - 2920#64, 8) := by region) : Spare r n q := by
  refine ⟨early_locals (part.trans (by region)) off,
    fun z mem => Apart.mono ?_ part⟩
  revert z
  unfold earlyFrame
  rv_each ⟨by region, by region, by region, by region, by region⟩

/-- So are the counters. -/
theorem spare_counters (site : ConnectSite B K r pow s b e rest n c t F m) {q : Word × Nat}
    (part : Part q (n + 1696#64, 64)) : Spare r n q := by
  refine ⟨early_outside (.head _) part, fun z mem => ?_⟩
  have stack := site.stack
  refine ((site.gaps (n + 1696#64, 64) (by simp)).1.mono part).mono_right ?_
  revert z
  unfold earlyFrame
  rv_each ⟨by region, by region, by region, by region, by region⟩

/-- Everything that the function needs survives stores to such ranges. -/
theorem EarlyOpen.spared (now : EarlyOpen site lib cell x spent F' G heap) (regs : EarlyRegs r w)
    (held : EarlyHeld r c y w heap) (kept : Keeps earlyKept q w) (idle : q 21 = q 22)
    (stores : Changes T heap out) (still : Frozen p heap out) (parts : ∀ z ∈ T, Spare r n z) :
    EarlyRegs r q ∧ EarlyHeld r c y q out ∧ EarlyOpen site lib cell x spent F' G out := by
  refine ⟨regs.after kept, ⟨idle, ?_, ?_⟩, now.stores stores still fun z mem => (parts z mem).1⟩
  · exact held.2.1.changes stores fun z mem => fun q' inside =>
      (parts z mem).2 q' (.tail _ inside)
  · unfold ScriptsOn
    rw [read_copied (changes_copy stores fun z mem => (parts z mem).2 _ (.head _))]
    exact held.2.2

/-- Everything that the function needs survives such a call. -/
theorem EarlyOpen.returned (now : EarlyOpen site lib cell x spent F' G heap) (regs : EarlyRegs r w)
    (held : EarlyHeld r c y w heap) (top : q 2 = w 2) (kept : Keeps CoreSha.saved q w)
    (stores : Changes T heap out) (still : Frozen p heap out) (parts : ∀ z ∈ T, Loose r z) :
    EarlyRegs r q ∧ EarlyHeld r c y q out ∧ EarlyOpen site lib cell x spent F' G out :=
  now.spared regs held (by rv_keeps)
    ((kept 21 (by decide)).trans (held.1.trans (kept 22 (by decide)).symm)) stores still
      fun z mem => (parts z mem).spare

/-- The same for a call that may change the ranges of the view. -/
theorem EarlyOpen.asked {k : Nat} {F'' : List (Word × Nat)}
    (now : EarlyOpen site lib cell x spent F' G heap) (regs : EarlyRegs r w)
    (held : EarlyHeld r c y w heap) (top : q 2 = w 2) (kept : Keeps CoreSha.saved q w)
    (step : Through H (V.room (r 14)) F' T k heap out) (still : Frozen p heap out)
    (grown : Spread H heap F' F'') (view : V.holds (r 14) s.utxos F'' out)
    (parts : ∀ z ∈ T, Loose r z) :
    EarlyRegs r q ∧ EarlyHeld r c y q out ∧
      EarlyOpen site lib cell none (spent + k) F'' G out := by
  have stack := site.stack
  refine ⟨regs.after (by rv_keeps), ⟨?_, ?_, ?_⟩,
    now.call step still grown view fun z mem => (parts z mem).early⟩
  · exact (kept 21 (by decide)).trans (held.1.trans (kept 22 (by decide)).symm)
  · exact held.2.1.after now.state step fun z mem => .inl fun q' inside =>
      (parts z mem).apart q' (.tail _ inside)
  · unfold ScriptsOn
    rw [read_copied (now.state.copy (q := (r 2 - 3000#64, 8)) step (by region) fun z mem =>
      .inl ((parts z mem).apart _ (.head _)))]
    exact held.2.2

/-- A larger number of requests. -/
theorem EarlyOpen.less {k : Nat} (now : EarlyOpen site lib cell x spent F' G heap)
    (le : spent ≤ k) : EarlyOpen site lib cell x k F' G heap :=
  { now with state := { now.state with over := now.state.over.less le } }

/-- The pointer to the manager keeps its value. -/
theorem EarlyOpen.pointer {site : ConnectSite B K r pow s b e rest n c t F m}
    (now : EarlyOpen site lib cell x spent F' [] heap) : readLE heap (r 10 + 80#64) 8 = n := by
  have := site.pointer
  have := fixed_copy now.state.over.same site.manager.2
  rv_fact

end BtcLean.Impl.ISA.RV64.Chain
