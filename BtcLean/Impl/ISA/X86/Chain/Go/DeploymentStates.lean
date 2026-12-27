import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt
import BtcLean.Impl.ISA.RV64.Chain.Go.DeploymentView
import BtcLean.Impl.ISA.X86.Chain.Go.Deployment
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall

/-!
  # Repeated questions about a deployment on x86-64

  `checkConnectBlock` asks `deploymentState` about three deployments, and about one of them
  again for each transaction. The function keeps its answers in maps and takes the lock of the
  block index. The structure of this file says what stays true between two calls. The theorem
  `deploymentStates` proves it from the code. The structure with the same name for RV64 says
  the same.

  Checked claims:
  * `leads_askDeployment`: a call of the function. Other ranges stay as they are.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Activation ChainAt DeploymentView Fresh Given Now Pool)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- For the chain at this address, the deployment `id` is active in the block after the headers
`l` exactly if `active id l` holds. The block index has to know these headers, see `known`. -/
structure DeploymentStates (G : Program) (S : Given) (D : DeploymentView) (chain : Word)
    (known : List BlockHeader → Prop) (active : Word → List BlockHeader → Prop) : Prop where
  /-- Only the ranges of the maps and the lock matter. -/
  same : ∀ {m m' ds}, D.holds m ds → (∀ s ∈ ds, Same s m m') → D.holds m' ds
  /-- The call. RBX has the last block of the chain. -/
  state : ∀ (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (ds : List (Word × Nat))
      (l : List BlockHeader),
    r 0 = chain → ChainAt G.base S (r 3) l → known l → (r 1).toNat < 5 → D.holds m ds →
    Ready G S r m [(r 4 + 8#64, 24)] ds D.deep D.cost → (∀ s ∈ ds, Able G.base S s) →
    (∀ s ∈ ds, Away s [(r 4, 8)]) → Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24) →
    Leads G.p G.lib ⟨deploymentBase, r, f, m, fs⟩
      (Returned G ⟨deploymentBase, r, f, m, fs⟩ ((r 4 + 8#64, 24) :: ds) D.cost fun q heap =>
        q 3 = 0#64 ∧ ((q 0).setWidth 8 = 3#8 ↔ active (r 1) l) ∧
          ∃ ds', D.holds heap ds' ∧ ∀ s ∈ ds', Fresh G.base m heap ds s)

variable {G : Program} {S : Given} {D : DeploymentView} {A : Activation} {m m' : Memory}
  {r : Nat → Word} {sp chain : Word} {known : List BlockHeader → Prop}
  {active : Word → List BlockHeader → Prop}
  {depth k : Nat} {w l new ks ds : List (Word × Nat)} {hl : List BlockHeader} {post : State → Prop}
  {g : Flags} {fs : Word}

/-- A call of `deploymentState`. The ranges `ks` stay as they are. -/
theorem leads_askDeployment (states : DeploymentStates G S D chain known active)
    (now : Now G.base S A sp depth w l new k m) (pool : Pool G.base S A sp l ds m)
    (other : Pool G.base S A sp l ks m) (far : ∀ s ∈ ds, Away s ks) (holds : D.holds m ds)
    (at10 : r 0 = chain) (node : ChainAt G.base S (r 3) hl) (here : known hl) (id : (r 1).toNat < 5)
    (stores : Changes w m m') (link : Canonical (readLE m' sp 8))
    (high : sp.toNat + 8 ≤ G.top) (clear : Away (sp, 8) [(sp + 8#64, 24)]) (forward : Forward r)
    (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (deep : D.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (cheap : D.cost ≤ k)
    (spill : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 24)) (home : Covered [(sp, 8)] l)
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - D.cost) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G.base S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ ds', D.holds heap ds' ∧
        Pool G.base S A sp l ds' heap ∧ (∀ s ∈ ds', Away s ks) ∧
          ∀ s ∈ ds', Fresh G.base A.mem heap ds s) ∧
        q 3 = 0#64 ∧ ((q 0).setWidth 8 = 3#8 ↔ active (r 1) hl) → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨deploymentBase, r, g, m', fs⟩ post := by
  subst top
  have ready := ready_pool now (qs := []) pool stores link high clear forward low_zero high_zero rfl
    thread sub use nofun deep cheap ⟨nofun, trivial⟩
  refine leads_renew (rs := [(r 4 + 8#64, 24)]) now pool other far
    (states.state r g m' fs ds hl at10 node here id
      (states.same holds (pool.same inner stores)) ready
      pool.able (fun s mem q one x hit other => by
        obtain ⟨u, two, part⟩ := home q one
        exact pool.away s mem u two x hit (part x other)) spill) stores rfl sub use inner cheap
        fun q g heap top same forward was after still spares out frozen => ?_
  obtain ⟨renew, other, bytes, error, on, ds', holds, fresh⟩ := out
  obtain ⟨pool, away, fresh⟩ := renew ds' fresh
  exact next q g heap top same forward was after still spares
    ⟨other, bytes, ⟨ds', holds, pool, away, fresh⟩, error, on⟩ frozen

end BtcLean.Impl.ISA.X86.Go
