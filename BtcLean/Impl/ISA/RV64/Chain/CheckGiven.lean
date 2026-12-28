import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectArgs
import BtcLean.Impl.ISA.RV64.Chain.FastSite
import BtcLean.Impl.ISA.RV64.Chain.Go.Bip34At
import BtcLean.Impl.ISA.RV64.Chain.Go.RepeatHashes
import BtcLean.Impl.ISA.RV64.Chain.Go.TreeGrow
import BtcLean.Impl.ISA.RV64.Chain.Model.ExtendTables
import BtcLean.Impl.ISA.RV64.Chain.SequenceInputs
import BtcLean.Impl.ISA.RV64.Chain.SigOpLimit

/-!
  # The inputs of btcd's checkConnectBlock on RV64

  Loading the coins adds new scripts to the inputs of the run. All other inputs stay.

  Checked claims:
  * `CheckGiven.extend`: more inputs keep the inputs of the function.
  * `fastAddable_extend`: they do not change the answer of `canFastAdd`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What no function changes during a call of `checkConnectBlock` with the registers `u`. The
cache is at `c`. The genesis block has the hash `g`. -/
structure CheckGiven (G : Program) (I : IndexView) (S : Go.Given) (u : Nat → Word)
    (l : List BlockHeader) (b : BtcLean.Block) (P : ChainParams) (bs : List Word) (c : Word)
    (g : Hash256) (f : List (BitVec 8) → Word) (i : Nat) (T : Hash256 → List BlockHeader)
    (tip : Word) (best : List BlockHeader) (points : List (Nat × Hash256)) : Prop where
  /-- The arguments. -/
  site : BtcdConnectArgs G S u l b P bs
  /-- The index and the best header chain. -/
  fast : FastSite G I S (u 10) f i T tip best points
  /-- The constants. -/
  constants : SequenceInputs G S
  /-- The limit for the signature operations. -/
  most : SigOpLimit G S
  /-- The parameters for BIP30 and BIP34. -/
  params : Bip34At G S (S.data (u 10 + 48#64)) P
  /-- The hashes of the two blocks that repeat a coinbase. -/
  hashes : RepeatHashes G S
  /-- The pointer to the hash of the genesis block can be read. -/
  first : Shown G.p.readable 8 (S.data (u 10 + 48#64) + 72#64, 8)
  /-- No function changes it. -/
  first' : Within S.I (S.data (u 10 + 48#64) + 72#64, 8)
  /-- It is not nil. -/
  some : S.data (S.data (u 10 + 48#64) + 72#64) ≠ 0#64
  /-- The hash of the genesis block. -/
  genesis : Text G S (S.data (S.data (u 10 + 48#64) + 72#64)) g.bytes
  /-- The pointer to the cache can be read. -/
  cache : Shown G.p.readable 8 (u 10 + 184#64, 8)
  /-- No function changes it. -/
  cache' : Within S.I (u 10 + 184#64, 8)
  /-- The cache. -/
  cached : S.data (u 10 + 184#64) = c
  /-- No function changes the height of the block. -/
  tall : Within S.I (u 12 + 64#64, 4)
  /-- The height. -/
  height : readLE S.start (u 12 + 64#64) 4 = BitVec.ofNat 64 l.length

variable {G : Program} {I : IndexView} {S S' : Go.Given} {u : Nat → Word} {l : List BlockHeader}
  {b : BtcLean.Block} {P : ChainParams} {bs : List Word} {c a : Word} {g H : Hash256}
  {f : List (BitVec 8) → Word} {i : Nat} {T : Hash256 → List BlockHeader} {tip : Word}
  {best : List BlockHeader} {points : List (Nat × Hash256)}

/-- More inputs keep the block index. -/
theorem Extends.index (e : Extends S S') (lib : IndexLibrary G I) (h : IndexAt G I S a f i) :
    IndexAt G I S' a f i where
  shown := h.shown
  own := e.within h.own
  map := by
    obtain ⟨ms, nodes, own⟩ := h.map
    refine ⟨ms, ?_, fun s mem => e.within (own s mem)⟩
    rw [e.read h.own]
    exact lib.nodes_same nodes fun s mem x hit => e.same x (own s mem x hit)

/-- More inputs keep the checkpoints. -/
theorem Extends.checkpoints (e : Extends S S') (h : CheckpointsAt G S a points) :
    CheckpointsAt G S' a points := by
  have base : S'.data a = S.data a := e.data (h.own.part (by region))
  have few := h.few
  have cell {j k n : Nat} (lt : j < points.length) (fit : k + n ≤ 16) :
      Part (S.data a + BitVec.ofNat 64 (16 * j + k), n) (S.data a, 16 * points.length) :=
    fun x hit => by
      simp only [Hits, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hit ⊢
      omega
  refine ⟨h.shown, e.within h.own, (e.read (h.own.part (by region))).trans h.size, few, ?_, ?_,
    h.low, fun j lt => ?_, fun j lt => ?_, fun j lt => ?_⟩
  all_goals rw [base]
  · exact h.cells
  · exact e.within h.inner
  · exact (e.read (h.inner.part (cell (k := 0) lt (by decide)))).trans (h.height j lt)
  · rw [e.read (h.inner.part (cell lt (by decide)))]
    exact h.some j lt
  · rw [e.read (h.inner.part (cell lt (by decide)))]
    exact e.text (h.hash j lt)

/-- More inputs keep the index and the best header chain. -/
theorem Extends.fast (e : Extends S S') (lib : IndexLibrary G I)
    (h : FastSite G I S a f i T tip best points) : FastSite G I S' a f i T tip best points := by
  have one := e.data h.field'
  have two := e.data h.head'
  exact { h with
    field' := e.within h.field'
    head' := e.within h.head'
    index := one ▸ Extends.index e lib h.index
    tree := e.tree h.tree
    view := two ▸ e.view h.view
    checkpoints := Extends.checkpoints e h.checkpoints
    lock := one ▸ h.lock
    lock' := two ▸ h.lock'
    apart := by
      rw [one, two]
      exact h.apart }

/-- More inputs keep the constants. -/
theorem Extends.sequenceInputs (e : Extends S S') (h : SequenceInputs G S) :
    SequenceInputs G S' :=
  have more : Model.Extend S S' := fun x own => ⟨e.sub x own, e.same x own⟩
  ⟨e.coinInputs h.coins, more.tables h.tables, more.globals h.globals, e.constant h.lock,
    e.constant h.limit, h.limitShown⟩

/-- More inputs do not change the answer of `canFastAdd`. -/
theorem fastAddable_extend (e : Extends S S') (h : FastSite G I S a f i T tip best points) :
    FastAddable S' f T H tip best points ↔ FastAddable S f T H tip best points := by
  unfold FastAddable
  refine exists_congr fun x => exists_congr fun rest => and_congr_right fun eq =>
    and_congr_right fun lt => ?_
  rw [e.back h.view.chain (by omega), e.status h.tree (by simp [eq])]

/-- More inputs keep the inputs of the function. -/
theorem CheckGiven.extend (e : Extends S S') (lib : IndexLibrary G I)
    (h : CheckGiven G I S u l b P bs c g f i T tip best points) :
    CheckGiven G I S' u l b P bs c g f i T tip best points := by
  have one := e.data h.site.field'
  have two := e.data h.first'
  refine ⟨Extends.connectArgs e h.site, Extends.fast e lib h.fast,
    Extends.sequenceInputs e h.constants, ⟨e.constant h.most.word, h.most.shown⟩, ?_, ?_, ?_, ?_,
    ?_, ?_, h.cache, e.within h.cache',
    (e.data h.cache').trans h.cached, e.within h.tall, (e.read h.tall).trans h.height⟩
  · have old := h.params
    rw [one]
    have three := e.data (a := S.data (u 10 + 48#64) + 128#64) (old.own.part (by region))
    exact ⟨old.some, old.shown, e.within old.own, (e.read (old.own.part (by region))).trans
      old.height, old.low, three ▸ old.known, three ▸ e.text old.hash, old.repeats, old.limit⟩
  · have old := h.hashes
    have three := e.data (a := 0xa86f70#64) (old.own.part (by region))
    have four := e.data (a := 0xa86f78#64) (old.own.part (by region))
    exact ⟨old.shown, e.within old.own, three ▸ old.one, four ▸ old.two, three ▸ e.text old.first,
      four ▸ e.text old.second⟩
  · rw [one]
    exact h.first
  · rw [one]
    exact e.within h.first'
  · rw [one, two]
    exact h.some
  · rw [one, two]
    exact e.text h.genesis

end BtcLean.Impl.ISA.RV64.Chain
