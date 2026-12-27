import BtcLean.Impl.ISA.RV64.Chain.Tip.HeldBlock
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipCalls
import BtcLean.Impl.ISA.X86.Chain.Tip.BlankBlock
import BtcLean.Impl.ISA.X86.Chain.Tip.TipStep

/-!
  # What `ConnectTip` and `DisconnectTip` need from other functions on x86-64

  Both functions read a block from a file, work on a coin view on top of the set of coins, and write
  the result into the set of coins. This file states what they need from the functions that both
  of them call. The x86-64 build inlines some functions of the RV64 build, so some fields here are
  claims about the memory of the node. Each claim about a function of the binary needs a proof.

  Checked claims:
  * `TipCalls` states the assumptions. It has no proof of its own.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady TipReady TipTurns TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The shared functions. The code is in the memory `m0`, and no call costs more than `c` units of
the room. -/
structure TipCalls (p : Permissions) (lib : Library) (H : Heap (UserData p)) (C : TipRest H)
    (K : ChainPlace) (T : TipPlace) (fs : Word) (m0 : Memory) (c : Nat) : Prop where
  /-- The `Chainstate` has the pointer to the pool of waiting transactions. -/
  waits : ∀ {f i V R Q m}, FullNode (user p) H (C.at f) K i V R Q m →
    Shown (reads p) 8 (K.state + 40#64, 8) ∧ readLE m (K.state + 40#64) 8 = T.waiting
  /-- The `Chainstate` has the pointer to its block files. -/
  files : ∀ {f i V R Q m}, FullNode (user p) H (C.at f) K i V R Q m →
    Shown (reads p) 8 (K.state + 72#64, 8) ∧ readLE m (K.state + 72#64) 8 = K.manager
  /-- The `ChainstateManager` has the pointer to the queue of events. -/
  hears : ∀ {f i V R Q m}, FullNode (user p) H (C.at f) K i V R Q m →
    Shown (reads p) 8 (K.state + 80#64, 8) ∧ readLE m (K.state + 80#64) 8 = K.chainman ∧
      Shown (reads p) 8 (K.chainman + 2008#64, 8) ∧
        readLE m (K.chainman + 2008#64) 8 = T.signals
  /-- An entry points to the hash of its block. -/
  hashes : ∀ {f i V R Q m e}, FullNode (user p) H (C.at f) K i V R Q m → e ∈ K.known →
    Shown (reads p) 8 (e, 8) ∧ ∃ a, readLE m e 8 = a ∧ a ≠ 0#64 ∧
      Shown (reads p) 1 (a, 32) ∧ HashIs T e a m
  /-- The program can add a reference to its block if it has few of them. -/
  counts : ∀ {f h i V R Q m}, FullNode (user p) H (C.at f) K i V R Q m → f.held = some h →
    h.refs < 2 ^ 30 →
      Owned (reads p) (writes p) 4 (h.control + 8#64, 4) ∧
        (∃ s ∈ R, Part (h.control + 8#64, 4) s) ∧
          readLE m (h.control + 8#64) 4 = BitVec.ofNat 64 h.refs ∧
            ∀ {heap}, Changes [(h.control + 8#64, 4)] m heap →
              readLE heap (h.control + 8#64) 4 = BitVec.ofNat 64 (h.refs + 1) →
                (C.at { f with held := some { h with refs := h.refs + 1 } }).Holds i V R heap
  /-- `steady_clock::now` returns some time. -/
  clock : ∀ {f i V R r g m}, TipReady p H C K m0 c f i V R [] r m →
    TipDoes p lib H C K c f i V R [] 11581472#64 r g m fs (Again [])
  /-- `LogInstance` returns the logger. -/
  log : ∀ {f i V R r g m}, TipReady p H C K m0 c f i V R [] r m →
    TipDoes p lib H C K c f i V R [] 8212912#64 r g m fs (Again [] fun q => q 0 = T.logger)
  /-- The log for time measurements is off. -/
  quiet : ∀ {f i V R r g m}, TipReady p H C K m0 c f i V R [] r m → r 7 = T.logger →
    r 6 = 16#64 → r 2 = 1#64 →
      TipDoes p lib H C K c f i V R [] 8213936#64 r g m fs
        (Again [] fun q => (q 0).setWidth 8 = 0#8)
  /-- `CoinsTip` returns the set of coins. -/
  coins : ∀ {f i V R r g m}, TipReady p H C K m0 c f i V R [] r m → r 7 = K.state →
    TipDoes p lib H C K c f i V R [] 4358928#64 r g m fs (Again [] fun q => q 0 = T.coins)
  /-- The constructor of a coin view. The view is on top of the set of coins. -/
  opens : ∀ {f i V R r g m v}, TipReady p H C K m0 c f i V R [(v, 456)] r m → f.layer = none →
    Owned (reads p) (writes p) 8 (v, 456) → r 7 = v → r 6 = T.coins → r 2 = 0#64 →
      TipDoes p lib H C K c { f with layer := some ⟨v, some f.coins⟩ } i V R [(v, 456)]
        6945056#64 r g m fs (Again [])
  /-- `Flush` writes the coins of the view into the set of coins. -/
  merges : ∀ {f v xs i V R r g m}, TipReady p H C K m0 c f i V R [] r m →
    f.layer = some ⟨v, some xs⟩ → r 7 = v →
      TipDoes p lib H C K c { f with coins := xs } i V R [] 6945920#64 r g m fs
        (Again [] fun q => (q 0).setWidth 8 ≠ 0#8)
  /-- The destructor of a coin view gives its object back. -/
  destroys : ∀ {f l i V R r g m}, TipReady p H C K m0 c f i V R [] r m → f.layer = some l →
    r 7 = l.place →
      TipDoes p lib H C K c { f with layer := none } i V R [] 3755968#64 r g m fs
        (Again [(l.place, 456)])
  /-- `FlushStateToDisk` writes the state to the disk if it is large. -/
  stores : ∀ {f i V R r g m ts}, TipReady p H C K m0 c f i V R (verdictParts T.verdict ts) r m →
    f.layer = none → r 7 = K.state → r 6 = T.verdict → r 2 = 1#64 → r 1 = 0#64 →
      VerdictAt (user p) H T.verdict 0#64 0#64 ts m →
        TipDoes p lib H C K c f i V R (verdictParts T.verdict ts) 4212336#64 r g m fs
          fun q E heap => (q 0).setWidth 8 ≠ 0#8 ∧ ∃ us, E = verdictParts T.verdict us ∧
            VerdictAt (user p) H T.verdict 0#64 0#64 us heap
  /-- `ReadBlockFromDisk` reads a block of the active chain or a stored block. The object becomes a
  part of the node. -/
  loads : ∀ {f i V R r g m s e}, TipReady p H C K m0 c f i V R [(s, 128)] r m → f.held = none →
    H.block m s 128 → BlankBlock p s m → e ∈ K.known →
      (e ∈ V.active ∨ V.status e &&& 8#64 ≠ 0#64) → r 7 = K.manager → r 6 = s + 16#64 →
        r 2 = e → TipDoes p lib H C K c { f with held := some ⟨e, s + 16#64, s, 1⟩ } i V R
          [(s, 128)] 2229008#64 r g m fs (Again [] fun q => (q 0).setWidth 8 ≠ 0#8)
  /-- The function gives a reference back. -/
  drops : ∀ {f h i V R r g m}, TipReady p H C K m0 c f i V R [] r m → f.held = some h →
    0 < h.refs → r 7 = h.control →
      TipDoes p lib H C K c { f with held := h.drop } i V R [] 1831392#64 r g m fs (Again [])
  /-- `SetTip` makes the chain of the coins the active chain. -/
  settles : ∀ {f i V R r g m e}, TipReady p H C K m0 c f i V R [] r m →
    NextChain K V f.coins e → r 7 = K.state + 88#64 → r 6 = e →
      Performs p lib H (C.at f) K c 1044480 V R [] 4639104#64 r g m fs fun _ i' V' _ E _ =>
        i' = i ∧ V'.active = f.coins ∧ Alike K V V' ∧ E = []
  /-- `UpdateTip` tells other parts of the program about the new tip. -/
  reports : ∀ {f i V R r g m e}, TipReady p H C K m0 c f i V R [] r m → f.coins = V.active →
    V.active.getLast? = some e → r 7 = K.state → r 6 = e →
      TipDoes p lib H C K c f i V R [] 4189568#64 r g m fs (Again [])

end BtcLean.Impl.ISA.X86.Chain
