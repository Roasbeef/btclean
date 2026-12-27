import BtcLean.Impl.ISA.RV64.Chain.Tip.BlankBlock
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipPlace
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipStep
import BtcLean.Impl.ISA.RV64.Chain.Tip.ViewShell

/-!
  # What `ConnectTip` and `DisconnectTip` need from other functions

  Both functions read a block from a file, work on a coin view on top of the set of coins, and write
  the result into the set of coins. This file states what they need from the functions that both
  of them call. The fields are claims about functions of the binary, so each of them needs a proof.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)}

/-- The 32 bytes at `a` are the hash of the entry `e`. -/
def HashIs (T : TipPlace) (e a : Word) (m : Memory) : Prop :=
  ∀ j < 4, readLE m (a + BitVec.ofNat 64 (8 * j)) 8 = T.hash e j

/-- The chain `ys` with the last entry `e` is the active chain with one more block or without its
last block. -/
def NextChain (K : ChainPlace) (V : ChainView) (ys : List Word) (e : Word) : Prop :=
  e ∈ K.known ∧ ((∃ xs t, ys = xs ++ [e] ∧ V.active = xs ++ [e, t] ∧ K.tree.prev t = e) ∨
    ∃ d, V.active.getLast? = some d ∧ K.tree.prev e = d ∧ ys = V.active ++ [e])

/-- The shared functions. The code is in the memory `m0`, and no call costs more than `c` units of
the room. -/
structure TipCalls (p : Permissions) (lib : Library) (H : Heap (Data p)) (C : TipRest H)
    (K : ChainPlace) (T : TipPlace) (m0 : Memory) (c : Nat) : Prop where
  /-- The `Chainstate` has the pointer to the pool of waiting transactions. -/
  waits : ∀ {f i V R Q m}, FullNode p H (C.at f) K i V R Q m →
    Shown p.readable 8 (K.state + 40#64, 8) ∧ readLE m (K.state + 40#64) 8 = T.waiting
  /-- The `ChainstateManager` has the pointer to the queue of events. -/
  hears : ∀ {f i V R Q m}, FullNode p H (C.at f) K i V R Q m →
    Shown p.readable 8 (K.chainman + 2008#64, 8) ∧
      readLE m (K.chainman + 2008#64) 8 = T.signals
  /-- `steady_clock::now` returns some time. -/
  clock : ∀ {f i V R r m}, TipReady p H C K m0 c f i V R [] r m →
    TipDoes p lib H C K c f i V R [] 8791374#64 r m (Again [])
  /-- `LogInstance` returns the logger. -/
  log : ∀ {f i V R r m}, TipReady p H C K m0 c f i V R [] r m →
    TipDoes p lib H C K c f i V R [] 6337428#64 r m (Again [] fun q => q 10 = T.logger)
  /-- The log for time measurements is off. -/
  quiet : ∀ {f i V R r m}, TipReady p H C K m0 c f i V R [] r m → r 10 = T.logger →
    r 11 = 16#64 → r 12 = 1#64 →
      TipDoes p lib H C K c f i V R [] 6338240#64 r m (Again [] fun q => q 10 = 0#64)
  /-- `CoinsTip` returns the set of coins. -/
  coins : ∀ {f i V R r m}, TipReady p H C K m0 c f i V R [] r m → r 10 = K.state →
    TipDoes p lib H C K c f i V R [] 3109484#64 r m (Again [] fun q => q 10 = T.coins)
  /-- The constructor of a coin view. The view is on top of the set of coins. -/
  opens : ∀ {f i V R r m v}, TipReady p H C K m0 c f i V R [(v, 456)] r m → f.layer = none →
    Owned p.readable p.writable 8 (v, 456) → r 10 = v → r 11 = T.coins → r 12 = 0#64 →
      TipDoes p lib H C K c { f with layer := some ⟨v, some f.coins⟩ } i V R [(v, 456)]
        5381740#64 r m (Again [])
  /-- A coin view has the table of the functions of its class. -/
  face : ∀ {f l i V R Q m}, FullNode p H (C.at f) K i V R Q m → f.layer = some l →
    readLE m l.place 8 = 13519552#64
  /-- `Flush` writes the coins of the view into the set of coins. -/
  merges : ∀ {f v xs i V R r m}, TipReady p H C K m0 c f i V R [] r m →
    f.layer = some ⟨v, some xs⟩ → r 10 = v →
      TipDoes p lib H C K c { f with coins := xs } i V R [] 5382546#64 r m
        (Again [] fun q => q 10 ≠ 0#64)
  /-- The destructor of the hash table of a view removes the coins from the view. -/
  empties : ∀ {f l i V R r m}, TipReady p H C K m0 c f i V R [] r m → f.layer = some l →
    r 10 = l.place + 368#64 →
      TipDoes p lib H C K c { f with layer := none } i V R [] 2621190#64 r m fun _ E heap =>
        ∃ cs, E = (l.place, 456) :: chunkParts cs ∧ ViewShell p H l.place cs heap
  /-- `FlushStateToDisk` writes the state to the disk if it is large. -/
  stores : ∀ {f i V R r m ts}, TipReady p H C K m0 c f i V R (verdictParts T.verdict ts) r m →
    f.layer = none → r 10 = K.state → r 11 = T.verdict → r 12 = 1#64 → r 13 = 0#64 →
      VerdictAt p H T.verdict 0#64 0#64 ts m →
        TipDoes p lib H C K c f i V R (verdictParts T.verdict ts) 2974060#64 r m fun q E heap =>
          q 10 ≠ 0#64 ∧ ∃ us, E = verdictParts T.verdict us ∧
            VerdictAt p H T.verdict 0#64 0#64 us heap
  /-- `ReadBlockFromDisk` reads a block of the active chain or a stored block. The object becomes a
  part of the node. -/
  loads : ∀ {f i V R r m s e}, TipReady p H C K m0 c f i V R [(s, 168)] r m → f.held = none →
    H.block m s 168 → BlankBlock p s m → e ∈ K.known →
      (e ∈ V.active ∨ V.status e &&& 8#64 ≠ 0#64) → r 10 = K.manager → r 11 = s + 56#64 →
        r 12 = e → TipDoes p lib H C K c { f with held := some ⟨e, s + 56#64, s, 1⟩ } i V R
          [(s, 168)] 1232136#64 r m (Again [] fun q => q 10 ≠ 0#64)
  /-- The function adds a reference to the block. -/
  shares : ∀ {f h i V R r m}, TipReady p H C K m0 c f i V R [] r m → f.held = some h →
    h.refs < 2 ^ 30 → r 10 = h.control + 48#64 → r 11 = 1#64 →
      TipDoes p lib H C K c { f with held := some { h with refs := h.refs + 1 } } i V R []
        8744824#64 r m (Again [])
  /-- The function gives a reference back. -/
  drops : ∀ {f h i V R r m}, TipReady p H C K m0 c f i V R [] r m → f.held = some h →
    0 < h.refs → r 10 = h.control →
      TipDoes p lib H C K c { f with held := h.drop } i V R [] 897296#64 r m (Again [])
  /-- `GetBlockHash` returns the hash of an entry. The caller has loaded the pointer to it. -/
  names : ∀ {f e i V R r m a}, TipReady p H C K m0 c f i V R [(a, 32)] r m → e ∈ K.known →
    Owned p.readable p.writable 8 (a, 32) → r 10 = a → r 11 = readLE m e 8 →
      TipDoes p lib H C K c f i V R [(a, 32)] 2894134#64 r m fun _ E heap =>
        E = [(a, 32)] ∧ HashIs T e a heap
  /-- `SetTip` makes the chain of the coins the active chain. -/
  settles : ∀ {f i V R r m e}, TipReady p H C K m0 c f i V R [] r m → NextChain K V f.coins e →
    r 10 = K.state + 88#64 → r 11 = e →
      Performs p lib H (C.at f) K c 1044480 V R [] 3332688#64 r m fun _ i' V' _ E _ =>
        i' = i ∧ V'.active = f.coins ∧ Alike K V V' ∧ E = []
  /-- `UpdateTip` tells other parts of the program about the new tip. -/
  reports : ∀ {f i V R r m e}, TipReady p H C K m0 c f i V R [] r m → f.coins = V.active →
    V.active.getLast? = some e → r 10 = K.state → r 11 = e →
      TipDoes p lib H C K c f i V R [] 2966650#64 r m (Again [])

end BtcLean.Impl.ISA.RV64.Chain
