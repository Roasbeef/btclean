import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall

/-!
  # The database of the block index

  The block index saves the new nodes with the method `Update` of the database.
  The method is a parameter, because btcd can use any database. It gets a
  closure that writes the nodes. The proofs rely only on what the method reads
  and on the ranges that it leaves alone.

  Checked claims:
  * `leads_update`: the call of `Update` keeps the set of new nodes.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- Every node of the set is the last block of a chain, and no function changes
its status. -/
def Nodes (G : Program) (S : Given) (K : Finset Word) : Prop :=
  ∀ x ∈ K, Within S.I (x + 112#64, 1) ∧ ∃ h l, ChainAt G S x (h :: l)

/-- The index at `i` has a database. Its method `Update` starts at `f`. -/
structure Database (G : Program) (V : IndexView) (S : Given) (i f : Word) : Prop where
  /-- The interface value can be read. -/
  shown : Shown G.p.readable 8 (i, 16)
  /-- No function changes it. -/
  own : Within S.I (i, 16)
  /-- The table has the address of the method. -/
  shown' : Shown G.p.readable 8 (readLE S.start i 8 + 48#64, 8)
  /-- No function changes it. -/
  own' : Within S.I (readLE S.start i 8 + 48#64, 8)
  /-- The address. -/
  method : readLE S.start (readLE S.start i 8 + 48#64) 8 = f
  /-- It is even. -/
  even : f.toNat % 2 = 0
  /-- `Update` runs the closure at X11, which saves the nodes of the set. The
  result is an error. It is nil if the database works. -/
  update : ∀ (S' : Given) (r : Nat → Word) (m : Memory) (hs : List (Word × Nat)) (K : Finset Word),
    Ready G S' r m [(r 2 + 8#64, 24)] ((r 11, 16) :: (i + 56#64, 8) :: hs) G.deep G.fee →
    r 10 = readLE S.start (i + 8#64) 8 → Shown G.p.readable 8 (r 11, 16) →
    readLE m (r 11) 8 = 0x2dde20#64 → readLE m (r 11 + 8#64) 8 = i →
    V.marks m (readLE m (i + 56#64) 8) hs K → Nodes G S' K →
    Leads G.p G.lib ⟨f, r, m⟩ (Returned G ⟨f, r, m⟩ [(r 2 + 8#64, 24)] G.fee fun q _ =>
      q 10 ≠ 0#64 → V.fails)

variable {G : Program} {S : Given} {A : Activation} {V : IndexView} {sp i f : Word} {depth k : Nat}
  {w l new hs : List (Word × Nat)} {m m' : Memory} {r : Nat → Word} {post : State → Prop}
  {K : Finset Word}

/-- The index saves the new nodes. The set is a pool of the caller. -/
theorem leads_update (db : Database G V S i f) (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l hs m) (object : r 10 = readLE S.start (i + 8#64) 8)
    (closure : Shown G.p.readable 8 (r 11, 16)) (code : readLE m' (r 11) 8 = 0x2dde20#64)
    (arg : readLE m' (r 11 + 8#64) 8 = i) (map : V.marks m' (readLE m' (i + 56#64) 8) hs K)
    (nodes : Nodes G S K) (stores : Changes w m m') (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (own : Covered [(r 11, 16), (i + 56#64, 8)] l)
    (inner : Covered w l) (cheap : G.fee ≤ k)
    (far : Away (sp + 8#64, 24) [(r 11, 16), (i + 56#64, 8)])
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - G.fee) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G S A sp l hs heap ∧ (∀ s ∈ hs, Same s m heap) ∧ (q 10 ≠ 0#64 → V.fails) →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨f, r, m'⟩ post := by
  subst top
  have ready := now.ready_pool pool stores link rfl thread sub use own deep cheap
    ⟨by simpa using far, trivial⟩
  exact leads_keep now pool (db.update S r m' hs K ready object closure code arg map nodes) stores
    rfl thread sub use inner cheap next

end BtcLean.Impl.ISA.RV64.Go
