import BtcLean.Impl.ISA.BlockImages.CoreActiveRV64
import BtcLean.Impl.ISA.RV64.Chain.Step.Alike
import BtcLean.Impl.ISA.RV64.Chain.Step.FreshPool
import BtcLean.Impl.ISA.RV64.Chain.Step.NodeStep
import BtcLean.Impl.ISA.RV64.Chain.Step.StepPlace
import BtcLean.Impl.ISA.RV64.Chain.Step.VerdictAt

/-!
  # What a step of Core's chain activation needs from other functions

  The step calls `ConnectTip` and `DisconnectTip` and some functions that update the pool of
  waiting transactions, warnings and counters of references. This file states what the step needs
  from them. The fields are claims about functions of the binary, so each of them needs a proof.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)}

/-- A function has kept the active chain, the candidates and the flags of the blocks. -/
def Calm (K : ChainPlace) (V V' : ChainView) : Prop := V'.active = V.active ∧ Alike K V V'

/-- The function returned to the stage `i` and kept the node. The further ranges are `E`. -/
def Rests (K : ChainPlace) (i : Stage) (V : ChainView) (E : List (Word × Nat)) : NodeClaim :=
  fun _ i' V' _ E' _ => i' = i ∧ Calm K V V' ∧ E' = E

/-- `ConnectTip` has looked at the block of the entry `e`, which comes after the tip. If the block
connects to the active chain, it is the new tip. If not, it has failed: the entry has the flag of a
failed block and is no candidate, and the verdict tells why. -/
def Connected (p : Permissions) (H : Heap (Data p)) (K : ChainPlace) (a : Word) (i : Stage)
    (V : ChainView) (fits : List Word → Word → Prop) (e : Word) : NodeClaim :=
  fun q i' V' _ E' heap => ∃ ts, E' = verdictParts a ts ∧
    (i' = { i with news := i.news + 1 } ∧ q 10 ≠ 0#64 ∧ fits V.active e ∧
        V'.active = V.active ++ [e] ∧ Alike K V V' ∧ VerdictAt p H a 0#64 0#64 ts heap ∨
      i' = i ∧ q 10 = 0#64 ∧ ¬fits V.active e ∧ V'.active = V.active ∧
        V'.tips.list.map V'.key = (V.tips.list.map V.key).filter (· ≠ e) ∧
          (∀ x ∈ K.known, x ≠ e → V'.status x &&& 104#64 = V.status x &&& 104#64) ∧
            V'.status e &&& 32#64 ≠ 0#64 ∧
              ∃ code, code ≠ 5#64 ∧ VerdictAt p H a 1#64 code ts heap)

/-- The functions that a step of the chain activation calls. A block of the entry `e` can come
after the chain `xs` if `fits xs e` holds. The code is in the memory `m0`, and no call costs more
than `c` units of the room and one mebibyte of the stack. -/
structure StepCalls (p : Permissions) (lib : Library) (H : Heap (Data p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (m0 : Memory) (c : Nat) :
    Prop where
  /-- The `Chainstate` has the pointer to the pool of waiting transactions. -/
  waits : ∀ {i V R Q m}, FullNode p H W K i V R Q m →
    Shown p.readable 8 (K.state + 40#64, 8) ∧ readLE m (K.state + 40#64) 8 = A.waiting
  /-- An empty pool for the transactions of disconnected blocks becomes a part of the node. -/
  opens : ∀ {k z V R Q m}, FullNode p H W K ⟨k, false, z⟩ V R Q m → FreshPool A.pool m →
    Owned p.readable p.writable 8 (A.pool, 112) → H.Owned m A.pool 112 →
      (∀ s ∈ Q :: nodeParts K V R, Apart s (A.pool, 112)) →
        W.Holds ⟨k, true, z⟩ V ((A.pool, 112) :: R) m
  /-- The function chooses the key of the hash table in this pool. -/
  keys : ∀ {i V R r m}, CallReady p H W K m0 c 1048576 i V R [(r 10, 16)] r m →
    Owned p.readable p.writable 8 (r 10, 16) →
      Performs p lib H W K c 1048576 V R [(r 10, 16)] 6399108#64 r m (Rests K i V [(r 10, 16)])
  /-- `DisconnectTip` removes the last block of the active chain. -/
  removes : ∀ {k V R r m ts xs d e}, CallReady p H W K m0 c 1048576 ⟨k, true, 0⟩ V R
      (verdictParts A.verdict ts) r m →
    r 10 = K.state → r 11 = A.verdict → r 12 = A.pool → VerdictAt p H A.verdict 0#64 0#64 ts m →
      V.active = xs ++ [d, e] → d ∈ K.known → e ∈ K.known →
        K.tree.prev e = d →
          Performs p lib H W K c 1048576 V R (verdictParts A.verdict ts)
            coreRV64DisconnectTipBase r m fun q i' V' _ E' heap => q 10 ≠ 0#64 ∧ i' = ⟨k, true, 0⟩ ∧
            V'.active = xs ++ [d] ∧ Alike K V V' ∧ ∃ ts, E' = verdictParts A.verdict ts ∧
              VerdictAt p H A.verdict 0#64 0#64 ts heap
  /-- `ConnectTip` checks and connects the next block. It gets the block of the best candidate from
  the caller and reads other blocks from a file. The caller has a reference to a block that it
  passes, and there is a bound for the number of references. -/
  connects : ∀ {k z V R r m ts d e x y}, CallReady p H W K m0 c 1048576 ⟨k, true, z⟩ V R
      (verdictParts A.verdict ts) r m →
    r 10 = K.state → r 11 = A.verdict → r 12 = e → r 14 = A.trace → r 15 = A.pool →
      VerdictAt p H A.verdict 0#64 0#64 ts m → V.active.getLast? = some d → e ∈ K.known →
        K.tree.prev e = d → Sound V.status e → V.active.length + 1 < 2 ^ 31 →
          k ≤ 2 ^ 30 → 48 * (z + 1) ≤ largeLimit → Shown p.readable 8 (r 13, 16) →
            H.Owned m (r 13) 16 →
            (∀ s ∈ callStack 1048576 r :: (verdictParts A.verdict ts ++ nodeParts K V R),
              Apart s (r 13, 16)) → readLE m (r 13) 8 = x → readLE m (r 13 + 8#64) 8 = y →
              (x = 0#64 ∧ y = 0#64 ∨ x = A.block ∧ y = A.control ∧ y ≠ 0#64 ∧ e = A.most) →
                Performs p lib H W K c 1048576 V R (verdictParts A.verdict ts)
                  coreRV64ConnectTipBase r m (Connected p H K A.verdict ⟨k, true, z⟩ V fits e)
  /-- The function adds a reference to the block of the caller. The counter has 32 bits, so there
  is a bound for the number of references. -/
  holds : ∀ {k z b V R r m}, CallReady p H W K m0 c 1048576 ⟨k, b, z⟩ V R [] r m →
    A.control ≠ 0#64 → k < 2 ^ 30 → r 10 = A.control + 48#64 → r 11 = 1#64 →
      Performs p lib H W K c 1048576 V R [] 8744824#64 r m (Rests K ⟨k + 1, b, z⟩ V [])
  /-- The function gives a reference back. The caller still has one. -/
  drops : ∀ {k z b V R r m}, CallReady p H W K m0 c 1048576 ⟨k + 1, b, z⟩ V R [] r m →
    A.control ≠ 0#64 → r 10 = A.control + 48#64 → r 11 = 18446744073709551615#64 →
      Performs p lib H W K c 1048576 V R [] 8744580#64 r m fun q i' V' R' E' heap =>
        q 10 ≠ 1#64 ∧ Rests K ⟨k, b, z⟩ V [] q i' V' R' E' heap
  /-- `InvalidChainFound` notes the best failed entry. -/
  blames : ∀ {i V R r m x}, CallReady p H W K m0 c 1048576 i V R [] r m → r 10 = K.state →
    r 11 = x → x ∈ K.known →
      Performs p lib H W K c 1048576 V R [] coreRV64InvalidChainBase r m (Rests K i V [])
  /-- `MaybeUpdateMempoolForReorg` puts the transactions of disconnected blocks back. -/
  refills : ∀ {k z V R r m}, CallReady p H W K m0 c 1048576 ⟨k, true, z⟩ V R [] r m →
    r 10 = K.state → r 11 = A.pool → r 12 = 1#64 →
      Performs p lib H W K c 1048576 V R [] 3015402#64 r m (Rests K ⟨k, true, z⟩ V [])
  /-- `CoinsTip` returns the set of coins. -/
  finds : ∀ {i V R r m}, CallReady p H W K m0 c 1048576 i V R [] r m → r 10 = K.state →
    Performs p lib H W K c 1048576 V R [] 3109484#64 r m fun q i' V' R' E' heap =>
      q 10 = A.coins ∧ Rests K i V [] q i' V' R' E' heap
  /-- `CTxMemPool::check` compares the pool of waiting transactions with the set of coins. -/
  checks : ∀ {i V R r m}, CallReady p H W K m0 c 1048576 i V R [] r m → A.waiting ≠ 0#64 →
    r 10 = A.waiting → r 11 = A.coins → r 12 = BitVec.ofNat 64 V.active.length →
      Performs p lib H W K c 1048576 V R [] 2827044#64 r m (Rests K i V [])
  /-- `CheckForkWarningConditions` sets the warning for a long fork. -/
  warns : ∀ {i V R r m}, CallReady p H W K m0 c 1048576 i V R [] r m → r 10 = K.state →
    Performs p lib H W K c 1048576 V R [] coreRV64ForkWarningBase r m (Rests K i V [])
  /-- The destructor of the pool for the transactions of disconnected blocks gives the memory of
  the pool back. -/
  closes : ∀ {k z V R r m}, CallReady p H W K m0 c 1048576 ⟨k, true, z⟩ V R [] r m → r 10 = A.pool →
    Performs p lib H W K c 1048576 V R [] 3597922#64 r m (Rests K ⟨k, false, z⟩ V [(A.pool, 112)])

end BtcLean.Impl.ISA.RV64.Chain
