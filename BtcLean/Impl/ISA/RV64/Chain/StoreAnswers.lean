import BtcLean.Impl.ISA.RV64.Chain.CoinLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.StoreSite

/-!
  # btcd asks its database for a block

  The function blockExists looks into the database if the block index does not say that the
  database has the block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- `View` runs the closure at X11, which asks for the block with the hash at `p`. The closure
writes the answer to `y`. The database does not have the block. This is the theorem that a proof
of the machine code would give. The BlockChain is at `b`, and the method `View` of its database
starts at `f`. -/
def StoreAnswers (G : Program) (C : CoinView) (b f : Word) : Prop :=
  ∀ (S : Given) (r : Nat → Word) (m : Memory) (y p : Word) (cs : List (Word × Nat))
      (c : CoinState) (K : Hash256),
    Ready G S r m [(r 2 + 8#64, 16), (y, 1)] ((r 11, 24) :: cs) C.deep (C.cost c.count) →
    (∀ s ∈ cs, Able G S s) → Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16) →
    Owned G.p.readable G.p.writable 1 (y, 1) → StoreSite G S b f →
    r 10 = readLE S.start (b + 40#64) 8 → Shown G.p.readable 8 (r 11, 24) →
    readLE m (r 11) 8 = 0x2ed788#64 → readLE m (r 11 + 8#64) 8 = y →
    readLE m (r 11 + 16#64) 8 = p → readLE m y 1 = 0#64 → Text G S p K.bytes →
    C.holds S m b cs c → c.stored K = none → Linked G.p C.code m →
    Leads G.p G.lib ⟨f, r, m⟩
      (Returned G ⟨f, r, m⟩ ([(r 2 + 8#64, 16), (y, 1)] ++ cs) (C.cost c.count) fun q heap =>
        (q 10 = 0#64 ∧ readLE heap y 1 = 0#64) ∧ Coins G C S b cs c.count m heap c)

end BtcLean.Impl.ISA.RV64.Chain
