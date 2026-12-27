import BtcLean.Impl.ISA.RV64.Chain.Tip.RefVector
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipCalls

/-!
  # What `DisconnectTip` needs from other functions

  The fields are claims about functions of the binary, so each of them needs a proof.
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

/-- The functions that `DisconnectTip` calls. The pool for the transactions of disconnected blocks
evicts at most `most` transactions for one block. -/
structure UndoCalls (p : Permissions) (lib : Library) (H : Heap (Data p)) (C : TipRest H)
    (K : ChainPlace) (T : TipPlace) (m0 : Memory) (c most : Nat) : Prop
    extends TipCalls p lib H C K T m0 c where
  /-- There are no prune locks. -/
  locks : ∀ {f i V R Q m}, FullNode p H (C.at f) K i V R Q m →
    Shown p.readable 8 (K.manager + 232#64, 8) ∧ readLE m (K.manager + 232#64) 8 = 0#64
  /-- `GetBestBlock` returns the hash of the last block of the view. -/
  bests : ∀ {f v xs e i V R r m a}, TipReady p H C K m0 c f i V R [(a, 32)] r m →
    f.layer = some ⟨v, some xs⟩ → xs.getLast? = some e →
      Owned p.readable p.writable 8 (a, 32) → r 10 = a → r 11 = v →
        TipDoes p lib H C K c f i V R [(a, 32)] 5379392#64 r m fun _ E heap =>
          E = [(a, 32)] ∧ HashIs T e a heap
  /-- `GetBlockHash` returns the hash of an entry. The caller has loaded the pointer to it. -/
  names : ∀ {f e i V R r m a}, TipReady p H C K m0 c f i V R [(a, 32)] r m → e ∈ K.known →
    Owned p.readable p.writable 8 (a, 32) → r 10 = a → r 11 = readLE m e 8 →
      TipDoes p lib H C K c f i V R [(a, 32)] 2894134#64 r m fun _ E heap =>
        E = [(a, 32)] ∧ HashIs T e a heap
  /-- `DisconnectBlock` removes the effect of the last block from the view. -/
  undoes : ∀ {f h v xs d e i V R r m}, TipReady p H C K m0 c f i V R [] r m →
    f.held = some h → h.entry = e → f.layer = some ⟨v, some (xs ++ [d, e])⟩ →
      d ∈ K.known → e ∈ K.known → K.tree.prev e = d → r 10 = K.state → r 11 = h.block →
        r 12 = e → r 13 = v →
          TipDoes p lib H C K c { f with layer := some ⟨v, some (xs ++ [d])⟩ } i V R []
            2962872#64 r m (Again [] fun q => q 10 = 0#64)
  /-- `AddTransactionsFromBlock` keeps the transactions of the block in the pool for disconnected
  blocks. It returns the transactions that had to leave this pool. -/
  recycles : ∀ {f h i V R r m a}, TipReady p H C K m0 c f i V R [(a, 24)] r m →
    f.held = some h → f.spare = [] → i.pool = true → Owned p.readable p.writable 8 (a, 24) →
      r 10 = a → r 11 = T.pool → r 12 = h.block + 80#64 →
        TipTurns p lib H C K c i V R [(a, 24)] 3600156#64 r m fun f' _ E heap =>
          ∃ xs bs, xs.length ≤ most ∧ f' = { f with spare := xs } ∧ E = (a, 24) :: bs ∧
            RefVector p a bs xs heap
  /-- `removeRecursive` removes a transaction from the pool of waiting transactions. -/
  evicts : ∀ {f x i V R r m}, TipReady p H C K m0 c f i V R [] r m → x ∈ f.spare →
    T.waiting ≠ 0#64 → r 10 = T.waiting → r 11 = x → r 12 = 2#64 →
      TipDoes p lib H C K c f i V R [] 2817368#64 r m (Again [])
  /-- The destructor of the vector of transactions gives them back. -/
  frees : ∀ {f i V R r m a bs}, TipReady p H C K m0 c f i V R ((a, 24) :: bs) r m →
    RefVector p a bs f.spare m → r 10 = a →
      TipDoes p lib H C K c { f with spare := [] } i V R ((a, 24) :: bs) 1122438#64 r m
        (Again [(a, 24)])
  /-- `BlockDisconnected` tells other parts of the program about the block. -/
  announces : ∀ {f h i V R r m a}, TipReady p H C K m0 c f i V R [(a, 16)] r m →
    f.held = some h → T.signals ≠ 0#64 → Owned p.readable p.writable 8 (a, 16) →
      readLE m a 8 = h.block → readLE m (a + 8#64) 8 = h.control → r 10 = T.signals →
        r 11 = a → r 12 = h.entry →
          TipDoes p lib H C K c f i V R [(a, 16)] 3156706#64 r m fun _ E heap =>
            E = [(a, 16)] ∧ readLE heap a 8 = h.block ∧ readLE heap (a + 8#64) 8 = h.control

end BtcLean.Impl.ISA.RV64.Chain
