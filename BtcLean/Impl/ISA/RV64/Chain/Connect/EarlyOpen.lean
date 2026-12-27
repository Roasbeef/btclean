import BtcLean.Impl.ISA.RV64.Chain.Connect.ConnectSite
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyRegs
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyState
import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
# The first part of `ConnectBlock`

Most steps before the loop change only the stack and the counters of the manager. So the block, the
state for the verdict and the best block of the view stay as they are.

Checked claims:

* `EarlyOpen.start`: the claims hold after the first stores of the function.
* `EarlyOpen.renew`: a step that leaves the view alone may change the block's flags and the state.
* `EarlyOpen.call`: a call may change the ranges of the view.
* `EarlyOpen.beside`, `EarlyOpen.stores`: the claims survive steps that change only the stack and
  the counters.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainState)
open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r : Nat → Word} {cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' F'' G T : List (Word × Nat)} {spent k : Nat} {m mid heap : Memory} {x : Option Hash256}

/-- What holds before the loop for the call `site`. If `x` is a hash, the view belongs to the block
with this hash. -/
structure EarlyOpen (_site : ConnectSite B K r pow s b e rest n c t F m) (lib : Library)
    (cell : Word) (x : Option Hash256) (spent : Nat) (F' G : List (Word × Nat)) (heap : Memory) :
    Prop where
  /-- The frame, the view and the caches. -/
  state : EarlyState V lib cell r K (connectOutside r n) F m s.utxos spent F' G heap
  /-- The block and the state for the verdict. -/
  ready : BlockReady p H pow b (r 11) (r 12) c heap
  /-- The best block. -/
  best : ∀ h ∈ x, B.best (r 14) h F' heap

/-- The function is at the offset `o` before its loop. The claim `hold` is about the registers and
the memory there. -/
def EarlyAt (site : ConnectSite B K r pow s b e rest n c t F m) (lib : Library) (cell : Word)
    (x : Option Hash256) (o : Word) (spent : Nat) (G : List (Word × Nat))
    (hold : (Nat → Word) → Memory → Prop) : State → Prop :=
  Reached (coreRV64ConnectBlockBase + o) fun u heap => EarlyRegs r u ∧ hold u heap ∧
    ∃ F', EarlyOpen site lib cell x spent F' G heap

variable {site : ConnectSite B K r pow s b e rest n c t F m}

/-- The flags of the block are an object of the caller. -/
theorem flags_outside : (r 11 + 104#64, 3) ∈ connectOutside r n := by simp

/-- So is the state for the verdict. -/
theorem verdict_outside : (r 12, 72) ∈ connectOutside r n := by simp

/-- The counters are an object of the caller. -/
theorem early_wide {q : Word × Nat} (h : Early r [(n + 1696#64, 64)] q) :
    Early r (connectOutside r n) q := h.imp_right fun ⟨z, hit, part⟩ =>
  ⟨z, by simp only [List.mem_singleton] at hit; simp [hit], part⟩

/-- A step that leaves the view alone. The flags are still valid and the state is still fresh. -/
theorem EarlyOpen.renew (now : EarlyOpen site lib cell x spent F' G mid)
    (step : Since H [] T k mid heap) (same : Frozen p mid heap)
    (parts : ∀ q ∈ T, Early r (connectOutside r n) q)
    (ready : BlockReady p H pow b (r 11) (r 12) c heap) :
    EarlyOpen site lib cell x (spent + k) F' G heap := by
  refine ⟨(now.state.beside step same parts).2, ready, fun h mem => ?_⟩
  refine B.after (now.best h mem) now.state.over.view step same (by simp) fun q hit f mine => ?_
  rcases parts q hit with ⟨part, -⟩ | ⟨y, only, part⟩
  · exact ((now.state.over.away _ (.head _) f (List.mem_append_left _ mine)).mono_right part).symm
  · exact ((now.state.over.away y (.tail _ (List.mem_append_right _ only)) f
      (List.mem_append_left _ mine)).mono_right part).symm

/-- A call that may change the ranges of the view, the stack and the counters. The view may then
belong to another block. -/
theorem EarlyOpen.call (now : EarlyOpen site lib cell x spent F' G mid)
    (step : Through H (V.room (r 14)) F' T k mid heap) (same : Frozen p mid heap)
    (grown : Spread H mid F' F'') (view : V.holds (r 14) s.utxos F'' heap)
    (parts : ∀ q ∈ T, Early r [(n + 1696#64, 64)] q) :
    EarlyOpen site lib cell none (spent + k) F'' G heap := by
  have new := now.state.call step same grown view fun q mem => early_wide (parts q mem)
  have inside {z : Word × Nat} (mem : z ∈ connectOutside r n) :
      z ∈ connectStack r :: (K.ranges ++ connectOutside r n) :=
    .tail _ (List.mem_append_right _ mem)
  have copy {z : Word × Nat} (mem : z ∈ connectOutside r n) (gap : Apart (n + 1696#64, 64) z) :
      Copy mid heap z.1 z.1 z.2 := by
    refine step.copy (now.state.over.mine z (inside mem)) fun q hit => ?_
    rcases List.mem_append.mp hit with hit | hit
    · exact now.state.over.away z (inside mem) q (List.mem_append_left _ hit)
    · rcases parts q hit with ⟨part, -⟩ | ⟨y, only, part⟩
      · exact ((site.gaps z mem).1.symm).mono part
      · rw [List.mem_singleton.mp only] at part
        exact gap.mono part
  exact ⟨new, now.ready.after same (copy flags_outside site.apart.2)
    (copy verdict_outside site.apart.1) (new.over.mine _ (inside flags_outside))
    (new.over.mine _ (inside verdict_outside)), by simp⟩

/-- A step that leaves the view alone and changes only the stack and the counters. -/
theorem EarlyOpen.beside (now : EarlyOpen site lib cell x spent F' G mid)
    (step : Since H [] T k mid heap) (same : Frozen p mid heap)
    (parts : ∀ q ∈ T, Early r [(n + 1696#64, 64)] q) :
    EarlyOpen site lib cell x (spent + k) F' G heap := by
  obtain ⟨through, new⟩ := now.state.beside step same fun q mem => early_wide (parts q mem)
  exact now.renew step same (fun q mem => early_wide (parts q mem))
    (now.call through same .refl new.over.view parts).ready

/-- Stores to the stack and to the counters. -/
theorem EarlyOpen.stores (now : EarlyOpen site lib cell x spent F' G mid)
    (stores : Changes T mid heap) (same : Frozen p mid heap)
    (parts : ∀ q ∈ T, Early r [(n + 1696#64, 64)] q) :
    EarlyOpen site lib cell x spent F' G heap :=
  now.beside (k := 0) (.changes stores fun q mem => by
    rcases parts q mem with ⟨part, -⟩ | ⟨z, hit, part⟩
    · exact taken_part (now.state.over.mine _ (.head _)) part
    · rw [List.mem_singleton.mp hit] at part
      exact taken_part (now.state.over.mine (n + 1696#64, 64)
        (.tail _ (List.mem_append_right _ (by simp)))) part) same parts

/-- The claims after the first stores to the frame. -/
theorem EarlyOpen.start (site : ConnectSite B K r pow s b e rest n c t F m)
    (stores : Changes [(r 2 - 3120#64, 3120)] m mid) (saved : ConnectEntry p lib cell r mid) :
    EarlyOpen site lib cell (s.headers.head?.map BlockHeader.hash) 0 F [] mid := by
  have stack := site.stack
  have part : Part (r 2 - 3120#64, 3120) (connectStack r) := by region
  have own : H.Owned m (r 2 - 3120#64) 3120 := taken_part (site.taken _ (.head _)) part
  have same := changes_frozen (p := p) stores (by simpa using by region)
  have step := Since.changes (H := H) stores (by simpa using own)
  have over := HandingOver.start (V := V) site.taken site.off site.view
  replace over := over.beside (B := []) step same (by simpa using .inl part) (by simp) (by simp)
  have now : EarlyState V lib cell r K (connectOutside r n) F m s.utxos 0 F [] mid := by
    refine ⟨saved, over, by simp, K.after site.caches same fun q mem => ?_, site.cached, site.gaps⟩
    exact changes_copy stores (by simpa using ((site.cached q mem).mono_right part).symm)
  have copy {z : Word × Nat} (mem : z ∈ connectOutside r n) : Copy m mid z.1 z.1 z.2 :=
    changes_copy stores (by simpa using (site.gaps z mem).1.symm.mono part)
  have mine {z : Word × Nat} (mem : z ∈ connectOutside r n) : H.Owned mid z.1 z.2 :=
    now.over.mine z (.tail _ (List.mem_append_right _ mem))
  refine ⟨now, site.ready.after same (copy flags_outside) (copy verdict_outside)
    (mine flags_outside) (mine verdict_outside), fun h mem => ?_⟩
  obtain ⟨y, head, rfl⟩ := Option.map_eq_some_iff.mp mem
  exact B.after (site.best y head) site.view step same (by simp) (by
    simpa using fun a k mine => ((site.off _ (.head _) (a, k) mine).mono_right part).symm)

end BtcLean.Impl.ISA.RV64.Chain
