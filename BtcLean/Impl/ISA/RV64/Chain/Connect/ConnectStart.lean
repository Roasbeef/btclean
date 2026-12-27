import BtcLean.Impl.ISA.RV64.Chain.Connect.BlockCount
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyBest
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyCheck
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyOption
import BtcLean.Impl.ISA.RV64.Chain.Connect.StartFrame

/-!
# The start of `ConnectBlock`

Checked claims:

* `startOpen`: from the entry of the function to the check for old outputs. A block that does not
  pass `CheckBlock` ends in the first rejection.
* `connectStart`: from the entry to the loop. The function rejects the block before its loop
  exactly if the block does not pass `CheckBlock` or breaks BIP30.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext bip30Rule)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' : List (Word × Nat)} {x : Option Hash256} {y : Hash256} {spent total : Nat}
  {m heap : Memory}

/-- The function rejects the block after the call of `CheckBlock`. -/
def BadBlock (_ : ConnectSite B K r pow s b e rest n c t F m) (lib : Library) (cell : Word)
    (out : State) : Prop :=
  ∃ code mid, CheckBlock.Blamed pow b (checkAsk r) code ∧
    (∀ q ∈ connectStack r :: (K.ranges ++ connectOutside r n), H.Owned mid q.1 q.2) ∧
    Reached (coreRV64ConnectBlockBase + 224#64) (fun u heap => EarlyRegs r u ∧
      (u 18 = r 10 ∧ u 19 = r 12 ∧ u 8 = r 2 - 4208#64) ∧ RejectedState p H (r 12) code mid heap ∧
        readLE heap (r 2 - 3080#64) 8 = 0#64 ∧
          ∃ F', EarlyState V lib cell r K (connectOutside r n) F m s.utxos
            (CheckBlock.checkCost b) F' [] heap) out

/-- The function passes `CheckBlock` and three comparisons, or it rejects the block. -/
theorem startOpen (host : Host p lib cell m) (code : Linked p CoreConnectRV64.image m)
    (coins : Linked p CoreCoinsRV64.image m) (headerCode : HeaderCode p m)
    (links : Linked p CoreLinksRV64.image m) (grows : Linked p CoreHeightsRV64.image m)
    (tools : EarlyTools B lib m) (site : ConnectSite B K r pow s b e rest n c t F m)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : CheckBlock.checkCost b + V.cost ≤ total) :
    Leads p lib ⟨coreRV64ConnectBlockBase, r, m⟩ fun out =>
      EarlyAt site lib cell none 862#64 (CheckBlock.checkCost b + V.cost) []
          (EarlyHeld r c b.header.hash) out ∧ CheckBlock.Wanted pow b (checkAsk r) ∨
        BadBlock site lib cell out := by
  refine (connectHash host code coins headerCode links grows tools site).bind ?_
  rintro ⟨_, u, heap⟩ ⟨rfl, regs, ⟨hash, u8⟩, F', now⟩
  refine (connectClock tools site regs hash u8 now).bind ?_
  rintro ⟨_, u, heap⟩ ⟨rfl, regs, ⟨⟨u18, idle, u8⟩, hash⟩, F', now⟩
  refine (connectCheck tools site regs u18 idle u8 hash now all (by omega)).bind ?_
  rintro ⟨_, u, heap⟩ (⟨⟨rfl, regs, ⟨idle, frame⟩, F', now⟩, wanted⟩ | bad)
  · refine (connectPrevious regs idle frame now).bind ?_
    rintro ⟨_, u, heap⟩ ⟨rfl, regs, ⟨⟨idle, u8⟩, frame, previous⟩, F', now⟩
    refine (connectBest tools regs idle u8 frame previous all few now).bind ?_
    rintro ⟨_, u, heap⟩ ⟨rfl, regs, ⟨idle, frame⟩, F', now⟩
    refine (connectGenesis tools regs idle frame now).bind ?_
    rintro ⟨_, u, heap⟩ ⟨rfl, regs, ⟨⟨idle, u8⟩, frame⟩, F', now⟩
    exact (connectOption tools regs idle u8 frame now).mono fun out done => .inl ⟨done, wanted⟩
  · exact .done (.inr bad)

/-- The room before the loop. -/
def startRoom (V : CoinView p H) (b : BtcLean.Block) : Nat :=
  CheckBlock.checkCost b + V.cost + outputTotal b.txs.val * V.cost + frameRoom b.txs.val.length

/-- The function enters the loop, or it rejects the block. -/
theorem connectStart (host : Host p lib cell m) (code : Linked p CoreConnectRV64.image m)
    (coins : Linked p CoreCoinsRV64.image m) (headerCode : HeaderCode p m)
    (links : Linked p CoreLinksRV64.image m) (grows : Linked p CoreHeightsRV64.image m)
    (tools : EarlyTools B lib m) (site : ConnectSite B K r pow s b e rest n c t F m)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : startRoom V b ≤ total) :
    Leads p lib ⟨coreRV64ConnectBlockBase, r, m⟩ fun out =>
      (AtLoop site lib cell (startRoom V b) out ∧ CheckBlock.Wanted pow b (checkAsk r) ∧
          (bip30Rule ChainParams.mainnet).Holds (s.headers, s.utxos, b)) ∨
        BadBlock site lib cell out ∨
          EarlyAt site lib cell none 1032#64 (startRoom V b) []
              (EarlyHeld r c b.header.hash) out ∧
            ¬(bip30Rule ChainParams.mainnet).Holds (s.headers, s.utxos, b) := by
  unfold startRoom at few ⊢
  refine (startOpen host code coins headerCode links grows tools site all (by omega)).bind ?_
  rintro ⟨_, u, heap⟩ (⟨⟨rfl, regs, held, F', now⟩, wanted⟩ | bad)
  · obtain ⟨some, many⟩ := checked_count wanted.2.2
    refine (connectOld site tools all (by omega) regs held now).bind ?_
    rintro ⟨_, u, heap⟩ (⟨⟨rfl, regs, held, F', now⟩, holds⟩ | ⟨⟨rfl, regs, held, F', now⟩, no⟩)
    · exact (startFrame site tools all few some many regs held now).mono fun out loop =>
        .inl ⟨loop, wanted, holds⟩
    · exact .done (.inr (.inr ⟨⟨rfl, regs, held, F', now.less (by omega)⟩, no⟩))
  · exact .done (.inr (.inl bad))

end BtcLean.Impl.ISA.RV64.Chain
