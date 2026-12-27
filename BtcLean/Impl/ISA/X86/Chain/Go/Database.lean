import BtcLean.Impl.ISA.RV64.Chain.Go.Database
import BtcLean.Impl.ISA.X86.Chain.Go.IndexLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall

/-!
  # The database of the block index

  The block index saves the new nodes with the method `Update` of the database.
  The method is a parameter, because btcd can use any database. It gets a
  closure that writes the nodes. The proofs rely only on what the method reads
  and on the ranges that it leaves alone.

  Checked claims:
  * `leads_update`: the call of `Update` keeps the set of new nodes.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation Given IndexView Nodes Now Pool)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open Wide

/-- The index at `i` has a database. Its method `Update` starts at `f`. -/
structure Database (G : Program) (V : IndexView) (S : Given) (i f : Word) : Prop where
  /-- The interface value can be read. -/
  shown : Shown (reads G.p) 8 (i, 16)
  /-- No function changes it. -/
  own : Within S.I (i, 16)
  /-- The table has the address of the method. -/
  shown' : Shown (reads G.p) 8 (readLE S.start i 8 + 48#64, 8)
  /-- No function changes it. -/
  own' : Within S.I (readLE S.start i 8 + 48#64, 8)
  /-- The address. -/
  method : readLE S.start (readLE S.start i 8 + 48#64) 8 = f
  /-- It is a canonical address. -/
  canonical : Canonical f
  /-- `Update` runs the closure at RBX, which saves the nodes of the set. The
  result is an error. It is nil if the database works. -/
  update : ∀ (S' : Given) (r : Nat → Word) (g : Flags) (m : Memory) (fs : Word)
    (hs : List (Word × Nat)) (K : Finset Word),
    Ready G S' r m [(r 4 + 8#64, 24)] ((r 3, 16) :: (i + 56#64, 8) :: hs) G.deep G.fee →
    r 0 = readLE S.start (i + 8#64) 8 → Shown (reads G.p) 8 (r 3, 16) →
    readLE m (r 3) 8 = 0x7a3540#64 → readLE m (r 3 + 8#64) 8 = i →
    V.marks m (readLE m (i + 56#64) 8) hs K → Nodes G.base S' K →
    Leads G.p G.lib ⟨f, r, g, m, fs⟩
      (Returned G ⟨f, r, g, m, fs⟩ [(r 4 + 8#64, 24)] G.fee fun q _ => q 0 ≠ 0#64 → V.fails)

variable {G : Program} {S : Given} {A : Activation} {V : IndexView} {sp i f : Word} {depth k : Nat}
  {w l new hs : List (Word × Nat)} {m m' : Memory} {r : Nat → Word} {post : State → Prop}
  {K : Finset Word} {g : Flags} {fs : Word}

/-- The index saves the new nodes. The set is a pool of the caller. -/
theorem leads_update (db : Database G V S i f) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l hs m) (object : r 0 = readLE S.start (i + 8#64) 8)
    (closure : Shown (reads G.p) 8 (r 3, 16)) (code : readLE m' (r 3) 8 = 0x7a3540#64)
    (arg : readLE m' (r 3 + 8#64) 8 = i) (map : V.marks m' (readLE m' (i + 56#64) 8) hs K)
    (nodes : Nodes G.base S K) (stores : Changes w m m') (link : Canonical (readLE m' sp 8))
    (high : sp.toNat + 8 ≤ G.top) (clear : Away (sp, 8) [(sp + 8#64, 24)]) (forward : Forward r)
    (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (own : Covered [(r 3, 16), (i + 56#64, 8)] l)
    (inner : Covered w l) (cheap : G.fee ≤ k)
    (far : Away (sp + 8#64, 24) [(r 3, 16), (i + 56#64, 8)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - G.fee) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G.base S A sp l hs heap ∧ (∀ s ∈ hs, Same s m heap) ∧ (q 0 ≠ 0#64 → V.fails) →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨f, r, g, m', fs⟩ post := by
  subst top
  have ready := ready_pool now pool stores link high clear forward low_zero
    high_zero rfl thread sub use own deep cheap
    ⟨by simpa using far, trivial⟩
  exact leads_keep now pool (db.update S r g m' fs hs K ready object closure code arg map nodes)
    stores rfl sub use inner cheap next

end BtcLean.Impl.ISA.X86.Go
