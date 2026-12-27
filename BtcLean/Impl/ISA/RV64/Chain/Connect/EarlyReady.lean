import BtcLean.Impl.ISA.RV64.Chain.Connect.ConnectSite
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyState

/-!
# The block and the verdict in the first part of `ConnectBlock`

Most steps before the loop change only the stack and the counters of the manager. So the block and
the state for the verdict stay as they are.

Checked claims:

* `EarlyState.start`: the state after the first stores of the function.
* `ConnectSite.ready_early`: the first stores leave the block and the verdict alone.
* `ConnectSite.beside`, `ConnectSite.stores`: so do later steps.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainState)
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r : Nat → Word} {cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' G T : List (Word × Nat)} {coins : UtxoSet} {spent k : Nat} {m mid heap : Memory}

/-- The state after the first stores to the frame. -/
theorem EarlyState.start (site : ConnectSite B K r pow s b e rest n c t F m)
    (stores : Changes [(r 2 - 3120#64, 3120)] m mid) (saved : ConnectEntry p lib cell r mid) :
    EarlyState V lib cell r K (connectOutside r n) F m s.utxos 0 F [] mid := by
  have stack := site.stack
  have part : Part (r 2 - 3120#64, 3120) (connectStack r) := by region
  have own : H.Owned m (r 2 - 3120#64) 3120 := taken_part (site.taken _ (.head _)) part
  have same := changes_frozen (p := p) stores (by simpa using by region)
  have step := Since.changes (H := H) stores (by simpa using own)
  have over := HandingOver.start (V := V) site.taken site.off site.view
  replace over := over.beside (B := []) step same (by
    simpa using .inl part) (by simp) (by simp)
  refine ⟨saved, over, by simp, K.after site.caches same fun q mem => ?_, site.cached, site.gaps⟩
  exact changes_copy stores (by simpa using ((site.cached q mem).mono_right part).symm)

/-- The first stores leave the block and the state for the verdict alone. -/
theorem ConnectSite.ready_early (site : ConnectSite B K r pow s b e rest n c t F m)
    (stores : Changes [(r 2 - 3120#64, 3120)] m mid)
    (now : EarlyState V lib cell r K (connectOutside r n) F m coins spent F' G mid) :
    BlockReady p H pow b (r 11) (r 12) c mid := by
  have part : Part (r 2 - 3120#64, 3120) (connectStack r) := by region
  have copy {z : Word × Nat} (mem : z ∈ connectOutside r n) : Copy m mid z.1 z.1 z.2 :=
    changes_copy stores (by simpa using (site.gaps z mem).1.symm.mono part)
  have mine {z : Word × Nat} (mem : z ∈ connectOutside r n) : H.Owned mid z.1 z.2 :=
    now.over.mine z (.tail _ (List.mem_append_right _ mem))
  exact site.ready.after now.over.same (copy (z := (r 11 + 104#64, 3)) (by simp))
    (copy (z := (r 12, 72)) (by simp)) (mine (z := (r 11 + 104#64, 3)) (by simp))
    (mine (z := (r 12, 72)) (by simp))

/-- A step that leaves the view alone and changes only the stack and the counters. -/
theorem ConnectSite.beside (site : ConnectSite B K r pow s b e rest n c t F m)
    (now : EarlyState V lib cell r K (connectOutside r n) F m coins spent F' G mid)
    (ready : BlockReady p H pow b (r 11) (r 12) c mid) (step : Since H [] T k mid heap)
    (same : Frozen p mid heap) (parts : ∀ q ∈ T, Early r [(n + 1696#64, 64)] q) :
    EarlyState V lib cell r K (connectOutside r n) F m coins (spent + k) F' G heap ∧
      BlockReady p H pow b (r 11) (r 12) c heap := by
  obtain ⟨through, new⟩ := now.beside step same fun q mem => (parts q mem).imp_right fun ⟨z, hit,
    part⟩ => ⟨z, by simp only [List.mem_singleton] at hit; simp [hit], part⟩
  have inside {z : Word × Nat} (mem : z ∈ connectOutside r n) :
      z ∈ connectStack r :: (K.ranges ++ connectOutside r n) :=
    .tail _ (List.mem_append_right _ mem)
  have copy {z : Word × Nat} (mem : z ∈ connectOutside r n) (gap : Apart (n + 1696#64, 64) z) :
      Copy mid heap z.1 z.1 z.2 := by
    refine through.copy (now.over.mine z (inside mem)) fun q hit => ?_
    rcases List.mem_append.mp hit with hit | hit
    · exact now.over.away z (inside mem) q (List.mem_append_left _ hit)
    · rcases parts q hit with ⟨part, -⟩ | ⟨y, only, part⟩
      · exact ((site.gaps z mem).1.symm).mono part
      · rw [List.mem_singleton.mp only] at part
        exact gap.mono part
  exact ⟨new, ready.after same (copy (z := (r 11 + 104#64, 3)) (by simp) site.apart.2)
    (copy (z := (r 12, 72)) (by simp) site.apart.1)
    (new.over.mine (r 11 + 104#64, 3) (inside (by simp)))
    (new.over.mine (r 12, 72) (inside (by simp)))⟩

/-- Stores to the stack and to the counters. -/
theorem ConnectSite.stores (site : ConnectSite B K r pow s b e rest n c t F m)
    (now : EarlyState V lib cell r K (connectOutside r n) F m coins spent F' G mid)
    (ready : BlockReady p H pow b (r 11) (r 12) c mid) (stores : Changes T mid heap)
    (same : Frozen p mid heap) (parts : ∀ q ∈ T, Early r [(n + 1696#64, 64)] q) :
    EarlyState V lib cell r K (connectOutside r n) F m coins spent F' G heap ∧
      BlockReady p H pow b (r 11) (r 12) c heap :=
  site.beside (k := 0) now ready (.changes stores fun q mem => by
    rcases parts q mem with ⟨part, -⟩ | ⟨z, hit, part⟩
    · exact taken_part (now.over.mine _ (.head _)) part
    · rw [List.mem_singleton.mp hit] at part
      exact taken_part (now.over.mine (n + 1696#64, 64)
        (.tail _ (List.mem_append_right _ (by simp)))) part) same parts

end BtcLean.Impl.ISA.RV64.Chain
