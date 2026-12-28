import BtcLean.Impl.ISA.RV64.Chain.Go.Commit
import BtcLean.Impl.ISA.X86.Chain.Go.ErrorLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall

/-!
  # Printing a range of a pool

  An error can have the id of a transaction. It lies in a pool, next to other ranges that the
  call leaves alone.

  Checked claims:
  * `leads_printIn`: `Sprintf` prints a value that lies in the pool.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation Fresh Given Now Pool)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : Activation} {sp : Word} {depth d k cost : Nat}
  {w l new hs rs qs : List (Word × Nat)} {m m' : Memory} {r : Nat → Word} {s : Word × Nat}
  {post : State → Prop}
  {g : Flags} {fs : Word}

/-- `Sprintf` with the arguments at RCX. One of them can lie in the pool. -/
theorem leads_printIn {j : Nat} (errors : ErrorLibrary G)
    (now : Now G.base S A sp depth w l new k m) (pool : Pool G.base S A sp l hs m)
    (mem : s ∈ hs) (stores : Changes w m m') (link : Canonical (readLE m' sp 8))
    (high : sp.toNat + 8 ≤ G.top) (clear : Away (sp, 8) [(sp + 8#64, 40)]) (forward : Forward r)
    (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 40)] w)
    (use : Covered [(sp + 8#64, 40)] l) (inner : Covered w l) (cheap : G.fee ≤ k)
    (format : 0x977000 ≤ (r 0).toNat ∧ (r 0).toNat + (r 3).toNat ≤ 0xb385b9 ∧
      (r 3).toNat ≤ 4096)
    (count : r 7 = BitVec.ofNat 64 j) (count' : r 6 = BitVec.ofNat 64 j) (few : j ≤ 8)
    (shown : Shown (reads G.p) 8 (r 1, 16 * j)) (show_ : Covered ((r 1, 16 * j) :: qs) l)
    (clear' : Away (sp + 8#64, 40) ((r 1, 16 * j) :: qs))
    (args : ∀ i < j, CoinPrintable G m' (qs ++ [s])
      (readLE m' (r 1 + BitVec.ofNat 64 (16 * i + 8)) 8)
      (readLE m' (r 1 + BitVec.ofNat 64 (16 * i)) 8))
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - G.fee) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 40)] m' heap →
      Pool G.base S A sp l hs heap ∧ (∀ s ∈ hs, Same s m heap) ∧ (q 3).toNat ≤ 2 ^ 16 ∧
        Fresh G.base m' heap [] (q 0, (q 3).toNat) ∧
          Owned (reads G.p) (writes G.p) 1 (q 0, (q 3).toNat) →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x4f2aa0#64, r, g, m', fs⟩ post := by
  subst top
  exact leads_keep now pool (errors.sprintf S r g m' fs (qs ++ [s]) j
    (ready_pool now (pool.sub fun _ one => List.mem_singleton.mp one ▸ mem) stores link high clear
      forward low_zero high_zero rfl thread sub use show_ deep cheap
      ⟨by simpa using clear', trivial⟩)
    format count count' few shown args) stores rfl sub use
    inner cheap next

end BtcLean.Impl.ISA.X86.Go
