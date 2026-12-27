import BtcLean.Impl.ISA.RV64.Chain.Go.ForkAt

/-!
  # The soft forks of btcd's network in memory

  The structure BlockChain points to the structure chaincfg.Params, which has the parameters of
  six soft forks. The structure BlockChain also has a slice with one map for each fork. The
  maps keep the states at the ends of the periods.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BlockRules

/-- The chain at `b` has the soft forks `F` and the maps at `p`. The cells of the slice start
at `a`. -/
structure DeploymentsAt (G : Program) (S : Given) (b a : Word) (F : Nat → SoftFork)
    (p : Nat → Word) : Prop where
  /-- The parameters of the network can be read. -/
  first : Shown G.p.readable 1 (readLE S.start (b + 48#64) 8, 1)
  /-- They have the parameters of the forks. -/
  fork : ∀ id < 6,
    ForkAt G S (readLE S.start (b + 48#64) 8 + 208#64 + BitVec.ofNat 64 (48 * id)) b (F id)
  /-- The slice in the chain object can be read. -/
  shown : Shown G.p.readable 8 (b + 312#64, 16)
  /-- No function changes it. -/
  own : Within S.I (b + 312#64, 16)
  /-- The cells of the slice. -/
  place : readLE S.start (b + 312#64) 8 = a
  /-- The number of the cells. -/
  size : readLE S.start (b + 320#64) 8 = 6#64
  /-- The cells can be read. -/
  cells : Shown G.p.readable 8 (a, 8 * 6)
  /-- No function changes them. -/
  cells' : Within S.I (a, 8 * 6)
  /-- The map of each fork. -/
  map : ∀ id < 6, readLE S.start (a + BitVec.ofNat 64 (8 * id)) 8 = p id

end BtcLean.Impl.ISA.RV64.Go
