import BtcLean.Impl.ISA.RV64.Chain.CoinExtend
import BtcLean.Impl.ISA.RV64.Chain.Go.BoxInputs
import BtcLean.Impl.ISA.RV64.Chain.Go.LastCheckpointAt
import BtcLean.Impl.ISA.RV64.Chain.Go.MaturityAt
import BtcLean.Impl.ISA.RV64.Chain.Go.RulesAt
import BtcLean.Impl.ISA.RV64.Chain.Go.ScriptHashClock
import BtcLean.Impl.ISA.RV64.Chain.JoinState

/-!
  # The arguments of btcd's checkConnectBlock on RV64

  The function gets the BlockChain, the node of the block, the block and the view.

  Checked claims:
  * `Extends.connectArgs`: more inputs keep the arguments.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The registers `u` at the call of the function, and what they point to. The block `b` comes
after the headers `l`. The last checkpoint has the height `last`. -/
structure BtcdConnectArgs (G : Program) (S : Given) (u : Nat → Word) (l : List BlockHeader)
    (b : BtcLean.Block) (P : ChainParams) (last : Option Nat) (bs : List Word) : Prop where
  /-- The stack frame. -/
  frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551368#64, 248)
  /-- The storage of the caller for the arguments. -/
  args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 40)
  /-- The hash of the last block in the view. -/
  place : Owned G.p.readable G.p.writable 8 (u 13 + 8#64, 32)
  /-- The pointer to the map of the view. -/
  view : Shown G.p.readable 8 (u 13, 8)
  /-- The function does not write to that pointer. -/
  away : Separate (joinWrites (u 2) (u 13)) [(u 13, 8)]
  /-- The return address. -/
  link : (u 1).toNat % 2 = 0
  /-- The goroutine. -/
  thread : u 27 = G.thread
  /-- The node. -/
  chain : ChainAt G S (u 11) (b.header :: l)
  /-- It is not the first block. -/
  more : l ≠ []
  /-- The heights stay small. -/
  low : l.length + 65536 ≤ 2 ^ 31
  /-- The pointer to the parameters can be read. -/
  field : Shown G.p.readable 8 (u 10 + 48#64, 8)
  /-- No function changes it. -/
  field' : Within S.I (u 10 + 48#64, 8)
  /-- The number of blocks before a coinbase transaction can be spent. -/
  old : MaturityAt G S (S.data (u 10 + 48#64))
  /-- The other parameters. -/
  rules : RulesAt G S (S.data (u 10 + 48#64)) P
  /-- The last checkpoint. -/
  point : LastCheckpointAt G S (u 10) last
  /-- The pointers to the caches for the scripts can be read. -/
  caches : Shown G.p.readable 8 (u 10 + 72#64, 32)
  /-- No function changes them. -/
  caches' : Within S.I (u 10 + 72#64, 32)
  /-- The block. -/
  box : BlockBoxAt G S (u 12) b
  /-- Its transactions passed the checks that need no coins. -/
  list : JoinTxs b.txs.val
  /-- There is a transaction. -/
  some : b.txs.val ≠ []
  /-- The transactions. -/
  at_bs : ∀ i < b.txs.val.length,
    bs[i]? = .some (S.data (S.data (u 12 + 72#64) + BitVec.ofNat 64 (8 * i)))
  /-- The first time of BIP16. -/
  clock : ScriptHashClock G S

variable {G : Program} {S S' : Given} {u : Nat → Word} {l : List BlockHeader}
  {b : BtcLean.Block} {P : ChainParams} {last : Option Nat} {bs : List Word} {a : Word}

/-- More inputs keep the parameters. -/
theorem Extends.rulesAt (e : Extends S S') (h : RulesAt G S a P) : RulesAt G S' a P where
  shown := h.shown
  own := e.within h.own
  bip65 := (e.read (h.own.part (by region))).trans h.bip65
  bip66 := (e.read (h.own.part (by region))).trans h.bip66
  interval := (e.read (h.own.part (by region))).trans h.interval
  low65 := h.low65
  low66 := h.low66
  small := h.small

/-- More inputs keep the last checkpoint. -/
theorem Extends.lastCheckpoint (e : Extends S S') (h : LastCheckpointAt G S a last) :
    LastCheckpointAt G S' a last where
  shown := h.shown
  own := e.within h.own
  value := by
    rw [e.data (h.own.part (by region)), e.data (h.own.part (by region))]
    refine h.value.imp_right fun ⟨n, len, one, two, three, four, five, six, own, value⟩ =>
      ⟨n, len, one, two, three, four, five, six, e.within own, ?_⟩
    exact (e.read (own.part (by region))).trans value

/-- More inputs keep the arguments. -/
theorem Extends.connectArgs (e : Extends S S') (site : BtcdConnectArgs G S u l b P last bs) :
    BtcdConnectArgs G S' u l b P last bs := by
  have at_ : S'.data (u 12 + 72#64) = S.data (u 12 + 72#64) :=
    e.data (site.box.own'.part (by region))
  exact { site with
    chain := e.chain site.chain
    field' := e.within site.field'
    old := by
      rw [e.data site.field']
      exact ⟨site.old.shown, e.within site.old.own, (e.read site.old.own).trans site.old.value⟩
    rules := by rw [e.data site.field']; exact Extends.rulesAt e site.rules
    point := Extends.lastCheckpoint e site.point
    caches' := e.within site.caches'
    box := e.blockBox site.box
    at_bs := fun i lt => by
      rw [at_, e.data (site.box.txs.at_ lt).2.1]
      exact site.at_bs i lt
    clock := e.scriptHashClock site.clock }

end BtcLean.Impl.ISA.RV64.Chain
