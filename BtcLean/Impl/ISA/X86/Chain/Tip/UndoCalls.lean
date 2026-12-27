import BtcLean.Impl.ISA.RV64.Chain.Tip.RefVector
import BtcLean.Impl.ISA.X86.Chain.Tip.TipCalls

/-!
  # What `DisconnectTip` needs from other functions on x86-64

  Checked claims:
  * `UndoCalls` states the assumptions. It has no proof of its own.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady TipReady TipTurns TipDoes TipCalls
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The functions that `DisconnectTip` calls. The pool for the transactions of disconnected blocks
evicts at most `most` transactions for one block. -/
structure UndoCalls (p : Permissions) (lib : Library) (H : Heap (UserData p)) (C : TipRest H)
    (K : ChainPlace) (T : TipPlace) (fs : Word) (m0 : Memory) (c most : Nat) : Prop
    extends TipCalls p lib H C K T fs m0 c where
  /-- There are no prune locks. -/
  locks : ∀ {f i V R Q m}, FullNode (user p) H (C.at f) K i V R Q m →
    Shown (reads p) 8 (K.manager + 232#64, 8) ∧ readLE m (K.manager + 232#64) 8 = 0#64
  /-- `GetBestBlock` returns the hash of the last block of the view. -/
  bests : ∀ {f v xs e i V R r g m a}, TipReady p H C K m0 c f i V R [(a, 32)] r m →
    f.layer = some ⟨v, some xs⟩ → xs.getLast? = some e →
      Owned (reads p) (writes p) 8 (a, 32) → r 7 = a → r 6 = v →
        TipDoes p lib H C K c f i V R [(a, 32)] 6942400#64 r g m fs fun _ E heap =>
          E = [(a, 32)] ∧ HashIs T e a heap
  /-- `DisconnectBlock` removes the effect of the last block from the view. -/
  undoes : ∀ {f h v xs d e i V R r g m}, TipReady p H C K m0 c f i V R [] r m →
    f.held = some h → h.entry = e → f.layer = some ⟨v, some (xs ++ [d, e])⟩ →
      d ∈ K.known → e ∈ K.known → K.tree.prev e = d → r 7 = K.state → r 6 = h.block →
        r 2 = e → r 1 = v →
          TipDoes p lib H C K c { f with layer := some ⟨v, some (xs ++ [d])⟩ } i V R []
            4158208#64 r g m fs (Again [] fun q => (q 0).setWidth 32 = 0#32)
  /-- `AddTransactionsFromBlock` keeps the transactions of the block in the pool for disconnected
  blocks. It returns the transactions that had to leave this pool. -/
  recycles : ∀ {f h i V R r g m a}, TipReady p H C K m0 c f i V R [(a, 24)] r m →
    f.held = some h → f.spare = [] → i.pool = true → Owned (reads p) (writes p) 8 (a, 24) →
      r 7 = a → r 6 = T.pool → r 2 = h.block + 80#64 →
        TipTurns p lib H C K c i V R [(a, 24)] 4982256#64 r g m fs fun f' _ E heap =>
          ∃ xs bs, xs.length ≤ most ∧ f' = { f with spare := xs } ∧ E = (a, 24) :: bs ∧
            RefVector (user p) a bs xs heap
  /-- `removeRecursive` removes a transaction from the pool of waiting transactions. -/
  evicts : ∀ {f x i V R r g m}, TipReady p H C K m0 c f i V R [] r m → x ∈ f.spare →
    T.waiting ≠ 0#64 → r 7 = T.waiting → r 6 = x → r 2 = 2#64 →
      TipDoes p lib H C K c f i V R [] 4011472#64 r g m fs (Again [])
  /-- The destructor of the vector of transactions gives them back. -/
  frees : ∀ {f i V R r g m a bs}, TipReady p H C K m0 c f i V R ((a, 24) :: bs) r m →
    RefVector (user p) a bs f.spare m → r 7 = a →
      TipDoes p lib H C K c { f with spare := [] } i V R ((a, 24) :: bs) 2090912#64 r g m fs
        (Again [(a, 24)])
  /-- `BlockDisconnected` tells other parts of the program about the block. -/
  announces : ∀ {f h i V R r g m a}, TipReady p H C K m0 c f i V R [(a, 16)] r m →
    f.held = some h → T.signals ≠ 0#64 → Owned (reads p) (writes p) 8 (a, 16) →
      readLE m a 8 = h.block → readLE m (a + 8#64) 8 = h.control → r 7 = T.signals →
        r 6 = a → r 2 = h.entry →
          TipDoes p lib H C K c f i V R [(a, 16)] 4409920#64 r g m fs fun _ E heap =>
            E = [(a, 16)] ∧ readLE heap a 8 = h.block ∧ readLE heap (a + 8#64) 8 = h.control

end BtcLean.Impl.ISA.X86.Chain
