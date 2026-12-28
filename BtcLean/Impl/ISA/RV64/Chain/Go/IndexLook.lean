import BtcLean.Impl.ISA.RV64.Chain.Go.IndexLibrary

/-!
  # The lookup of a key in the map of btcd's block index

  The Go expression `node, ok := index[hash]` calls `mapaccess2` of the runtime. It returns the
  address of the value and a flag. All values of the map are addresses of nodes, so a value is
  nil only if the key is missing.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- `mapaccess2` returns the address of the value of the key at X12, and whether the map at X11
has the key. This is the theorem that a proof of its machine code would give. -/
def IndexLook (G : Program) (V : IndexView) : Prop :=
  ∀ (S : Given) (r : Nat → Word) (m : Memory) (ms : List (Word × Nat))
      (f : List (BitVec 8) → Word) (n : Nat),
    r 10 = nodesType → V.nodes m (r 11) ms f n →
    Ready G S r m [(r 2 + 8#64, 24)] ((r 12, 32) :: ms) G.deep 0 →
    Shown G.p.readable 1 (r 12, 32) →
    Leads G.p G.lib ⟨0x1d648#64, r, m⟩
      (Returned G ⟨0x1d648#64, r, m⟩ [(r 2 + 8#64, 24)] 0 fun q heap =>
        Shown G.p.readable 8 (q 10, 8) ∧ readLE heap (q 10) 8 = f (keyAt m (r 12) 32) ∧
          q 11 = if f (keyAt m (r 12) 32) = 0#64 then 0#64 else 1#64)

end BtcLean.Impl.ISA.RV64.Go
