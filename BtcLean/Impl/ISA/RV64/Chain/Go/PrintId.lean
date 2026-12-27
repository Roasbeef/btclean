import BtcLean.Impl.ISA.RV64.Chain.Go.Commit
import BtcLean.Impl.ISA.RV64.Chain.Go.ErrorLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall

/-!
  # Printing a range of a pool

  An error can have the id of a transaction. It lies in a pool, next to other ranges that the
  call leaves alone.

  Checked claims:
  * `Now.ready_one`: a callee can rely on one range of the pool.
  * `leads_printIn`: `Sprintf` prints a value that lies in the pool.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : Activation} {sp : Word} {depth d k cost : Nat}
  {w l new hs rs qs : List (Word × Nat)} {m m' : Memory} {r : Nat → Word} {s : Word × Nat}
  {post : State → Prop}

/-- A callee can rely on one range of the pool. -/
theorem Now.ready_one (now : Now G S A sp depth w l new k m) (pool : Pool G S A sp l hs m)
    (mem : s ∈ hs) (stores : Changes w m m') (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (sub : Covered rs w) (use : Covered rs l) (show_ : Covered qs l)
    (deep : d ≤ depth) (cheap : cost ≤ k) (separate : Separate rs qs) :
    Ready G S r m' rs (qs ++ [s]) d cost :=
  now.ready_pool (pool.sub fun _ one => List.mem_singleton.mp one ▸ mem) stores link top thread sub
    use show_ deep cheap separate

/-- `Sprintf` with the arguments at X12. One of them can lie in the pool. -/
theorem leads_printIn {j : Nat} (errors : ErrorLibrary G)
    (now : Now G S A sp depth w l new k m) (pool : Pool G S A sp l hs m) (mem : s ∈ hs)
    (stores : Changes w m m') (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 40)] w)
    (use : Covered [(sp + 8#64, 40)] l) (inner : Covered w l) (cheap : G.fee ≤ k)
    (format : 0x450000 ≤ (r 10).toNat ∧ (r 10).toNat + (r 11).toNat ≤ 0x5f95e1 ∧
      (r 11).toNat ≤ 4096)
    (count : r 13 = BitVec.ofNat 64 j) (count' : r 14 = BitVec.ofNat 64 j) (few : j ≤ 8)
    (shown : Shown G.p.readable 8 (r 12, 16 * j)) (show_ : Covered ((r 12, 16 * j) :: qs) l)
    (clear : Away (sp + 8#64, 40) ((r 12, 16 * j) :: qs))
    (args : ∀ i < j, CoinPrintable G m' (qs ++ [s])
      (readLE m' (r 12 + BitVec.ofNat 64 (16 * i + 8)) 8)
      (readLE m' (r 12 + BitVec.ofNat 64 (16 * i)) 8))
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - G.fee) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 40)] m' heap →
      Pool G S A sp l hs heap ∧ (∀ s ∈ hs, Same s m heap) ∧ (q 11).toNat ≤ 2 ^ 16 ∧
        Fresh G m' heap [] (q 10, (q 11).toNat) ∧
          Owned G.p.readable G.p.writable 1 (q 10, (q 11).toNat) →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0xcc9c8#64, r, m'⟩ post := by
  subst top
  exact leads_keep now pool (errors.sprintf S r m' (qs ++ [s]) j
    (now.ready_one pool mem stores link rfl thread sub use show_ deep cheap
      ⟨by simpa using clear, trivial⟩) format count count' few shown args) stores rfl thread sub use
    inner cheap next

end BtcLean.Impl.ISA.RV64.Go
