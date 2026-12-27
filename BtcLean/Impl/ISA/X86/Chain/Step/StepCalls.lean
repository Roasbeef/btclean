import BtcLean.Impl.ISA.BlockImages.CoreActiveAMD64
import BtcLean.Impl.ISA.RV64.Chain.Step.StepCalls
import BtcLean.Impl.ISA.X86.Chain.Step.CallReady

/-!
  # What a step of Core's chain activation needs from other functions on x86-64

  The step calls `ConnectTip` and `DisconnectTip` and some functions that update the pool of
  waiting transactions and the warnings. This file states what the step needs from them. The fields
  are claims about functions of the binary, so each of them needs a proof. The program itself
  changes the counter of references to the block of the caller, which is a part of the node.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)}

/-- `ConnectTip` has looked at the block of the entry `e`, which comes after the tip. If the block
connects to the active chain, it is the new tip. If not, it has failed: the entry has the flag of a
failed block and is no candidate, and the verdict tells why. -/
def Connected (p : Permissions) (H : Heap (UserData p)) (K : ChainPlace) (a : Word) (i : Stage)
    (V : ChainView) (fits : List Word → Word → Prop) (e : Word) : NodeClaim :=
  fun q i' V' _ E' heap => ∃ ts, E' = verdictParts a ts ∧
    (i' = { i with news := i.news + 1 } ∧ (q 0).setWidth 8 ≠ 0#8 ∧ fits V.active e ∧
        V'.active = V.active ++ [e] ∧ Alike K V V' ∧ VerdictAt (user p) H a 0#64 0#64 ts heap ∨
      i' = i ∧ (q 0).setWidth 8 = 0#8 ∧ ¬fits V.active e ∧ V'.active = V.active ∧
        V'.tips.list.map V'.key = (V.tips.list.map V.key).filter (· ≠ e) ∧
          (∀ x ∈ K.known, x ≠ e → V'.status x &&& 104#64 = V.status x &&& 104#64) ∧
            V'.status e &&& 32#64 ≠ 0#64 ∧
              ∃ code, code ≠ 5#64 ∧ VerdictAt (user p) H a 1#64 code ts heap)

/-- The functions that a step of the chain activation calls. A block of the entry `e` can come
after the chain `xs` if `fits xs e` holds. The code is in the memory `m0`, and no call costs more
than `c` units of the room and one mebibyte of the stack. -/
structure StepCalls (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (fs : Word) (m0 : Memory)
    (c : Nat) : Prop where
  /-- The `Chainstate` has the pointer to the pool of waiting transactions. -/
  waits : ∀ {i V R Q m}, FullNode (user p) H W K i V R Q m →
    Shown (reads p) 8 (K.state + 40#64, 8) ∧ readLE m (K.state + 40#64) 8 = A.waiting
  /-- An empty pool for the transactions of disconnected blocks becomes a part of the node. -/
  opens : ∀ {k z V R Q m}, FullNode (user p) H W K ⟨k, false, z⟩ V R Q m → FreshPool A.pool m →
    Owned (reads p) (writes p) 8 (A.pool, 112) → H.Owned m A.pool 112 →
      (∀ s ∈ Q :: nodeParts K V R, Apart s (A.pool, 112)) →
        W.Holds ⟨k, true, z⟩ V ((A.pool, 112) :: R) m
  /-- The function chooses the key of the hash table in this pool. -/
  keys : ∀ {i V R r f m}, CallReady p H W K m0 c 1048576 i V R [(r 7, 16)] r m →
    Owned (reads p) (writes p) 8 (r 7, 16) →
      Performs p lib H W K c 1048576 V R [(r 7, 16)] 8297552#64 r f m fs (Rests K i V [(r 7, 16)])
  /-- `DisconnectTip` removes the last block of the active chain. -/
  removes : ∀ {k V R r f m ts xs d e}, CallReady p H W K m0 c 1048576 ⟨k, true, 0⟩ V R
      (verdictParts A.verdict ts) r m →
    r 7 = K.state → r 6 = A.verdict → r 2 = A.pool →
      VerdictAt (user p) H A.verdict 0#64 0#64 ts m →
      V.active = xs ++ [d, e] → d ∈ K.known → e ∈ K.known → K.tree.prev e = d →
        Performs p lib H W K c 1048576 V R (verdictParts A.verdict ts)
        coreAMD64DisconnectTipBase r f m fs fun q i' V' _ E' heap =>
          (q 0).setWidth 8 ≠ 0#8 ∧ i' = ⟨k, true, 0⟩ ∧
          V'.active = xs ++ [d] ∧ Alike K V V' ∧ ∃ ts, E' = verdictParts A.verdict ts ∧
            VerdictAt (user p) H A.verdict 0#64 0#64 ts heap
  /-- `ConnectTip` checks and connects the next block. It gets the block of the best candidate from
  the caller and reads other blocks from a file. The caller has a reference to a block that it
  passes, and there is a bound for the number of references. -/
  connects : ∀ {k z V R r f m ts d e x y}, CallReady p H W K m0 c 1048576 ⟨k, true, z⟩ V R
      (verdictParts A.verdict ts) r m →
    r 7 = K.state → r 6 = A.verdict → r 2 = e → r 8 = A.trace → r 9 = A.pool →
      VerdictAt (user p) H A.verdict 0#64 0#64 ts m → V.active.getLast? = some d → e ∈ K.known →
        K.tree.prev e = d → Sound V.status e → V.active.length + 1 < 2 ^ 31 →
          k ≤ 2 ^ 30 → z < 2 ^ 31 → Shown (reads p) 8 (r 1, 16) → H.Owned m (r 1) 16 →
            (∀ s ∈ callStack 1048576 r :: (verdictParts A.verdict ts ++ nodeParts K V R),
              Apart s (r 1, 16)) → readLE m (r 1) 8 = x → readLE m (r 1 + 8#64) 8 = y →
              (x = 0#64 ∧ y = 0#64 ∨ x = A.block ∧ y = A.control ∧ y ≠ 0#64 ∧ e = A.most) →
                Performs p lib H W K c 1048576 V R (verdictParts A.verdict ts)
                    coreAMD64ConnectTipBase r f m
                  fs (Connected p H K A.verdict ⟨k, true, z⟩ V fits e)
  /-- The counter of the references to the block of the caller is a part of the node. -/
  counts : ∀ {i V R Q m}, FullNode (user p) H W K i V R Q m → A.control ≠ 0#64 →
    Owned (reads p) (writes p) 8 (A.control + 8#64, 8) ∧ ∃ s ∈ R, Part (A.control + 8#64, 8) s
  /-- The program can add a reference if it has few of them. -/
  holds : ∀ {k z b V R Q m heap}, FullNode (user p) H W K ⟨k, b, z⟩ V R Q m → A.control ≠ 0#64 →
    k < 2 ^ 30 → Changes [(A.control + 8#64, 4)] m heap →
      readLE heap (A.control + 8#64) 4 =
        ((readLE m (A.control + 8#64) 4).setWidth 32 + 1#32).setWidth 64 →
          W.Holds ⟨k + 1, b, z⟩ V R heap
  /-- The program can give a reference back. The caller still has one. -/
  drops : ∀ {k z b V R Q m}, FullNode (user p) H W K ⟨k + 1, b, z⟩ V R Q m → A.control ≠ 0#64 →
    readLE m (A.control + 8#64) 4 ≠ 1#64 ∧ ∀ {heap}, Changes [(A.control + 8#64, 4)] m heap →
      readLE heap (A.control + 8#64) 4 =
        ((readLE m (A.control + 8#64) 4).setWidth 32 - 1#32).setWidth 64 →
          W.Holds ⟨k, b, z⟩ V R heap
  /-- `InvalidChainFound` notes the best failed entry. -/
  blames : ∀ {i V R r f m x}, CallReady p H W K m0 c 1048576 i V R [] r m → r 7 = K.state → r 6 = x
      →
    x ∈ K.known → Performs p lib H W K c 1048576 V R [] coreAMD64InvalidChainBase r f m fs (Rests K
        i V [])
  /-- `MaybeUpdateMempoolForReorg` puts the transactions of disconnected blocks back. -/
  refills : ∀ {k z V R r f m}, CallReady p H W K m0 c 1048576 ⟨k, true, z⟩ V R [] r m →
    r 7 = K.state → r 6 = A.pool → r 2 = 1#64 →
      Performs p lib H W K c 1048576 V R [] 4270000#64 r f m fs (Rests K ⟨k, true, z⟩ V [])
  /-- `CoinsTip` returns the set of coins. -/
  finds : ∀ {i V R r f m}, CallReady p H W K m0 c 1048576 i V R [] r m → r 7 = K.state →
    Performs p lib H W K c 1048576 V R [] coreAMD64CoinsTipBase r f m fs fun q i' V' R' E' heap =>
      q 0 = A.coins ∧ Rests K i V [] q i' V' R' E' heap
  /-- `CTxMemPool::check` compares the pool of waiting transactions with the set of coins. -/
  checks : ∀ {i V R r f m}, CallReady p H W K m0 c 1048576 i V R [] r m → A.waiting ≠ 0#64 →
    r 7 = A.waiting → r 6 = A.coins → r 2 = BitVec.ofNat 64 V.active.length →
      Performs p lib H W K c 1048576 V R [] 4025312#64 r f m fs (Rests K i V [])
  /-- `CheckForkWarningConditions` sets the warning for a long fork. -/
  warns : ∀ {i V R r f m}, CallReady p H W K m0 c 1048576 i V R [] r m → r 7 = K.state →
    Performs p lib H W K c 1048576 V R [] coreAMD64ForkWarningBase r f m fs (Rests K i V [])
  /-- The destructor of the pool for the transactions of disconnected blocks gives the memory of
  the pool back. -/
  closes : ∀ {k z V R r f m}, CallReady p H W K m0 c 1048576 ⟨k, true, z⟩ V R [] r m →
    r 7 = A.pool →
    Performs p lib H W K c 1048576 V R [] 4979312#64 r f m fs (Rests K ⟨k, false, z⟩ V [(A.pool,
        112)])

end BtcLean.Impl.ISA.X86.Chain
