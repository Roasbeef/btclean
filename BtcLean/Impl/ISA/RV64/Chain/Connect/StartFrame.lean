import BtcLean.Impl.ISA.RV64.Chain.Connect.RunStart

/-!
# From the script flags to the loop in `ConnectBlock`

Checked claims:

* `startFrame`: after the check for old outputs the function computes the script flags, requests its
  two blocks, and enters the loop with the first state.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' : List (Word × Nat)} {x : Option Hash256} {y : Hash256} {spent total : Nat}
  {m heap : Memory}

/-- The function is at the start of the loop. No transaction is connected so far. -/
def AtLoop (site : ConnectSite B K r pow s b e rest n c t F m) (lib : Library) (cell : Word)
    (spent : Nat) (out : State) : Prop :=
  ∃ v F' D U, (out.pc = coreRV64ConnectBlockBase + 1810#64 ∧ out.regs 14 = v ∧
      readLE out.mem (r 11 + 80#64) 8 = v) ∧ BlockReady p H pow b (r 11) (r 12) c out.mem ∧
    RunState V lib cell r (mainContext s b) (K.wide (connectOutside r n) out.mem) F m (out.regs 8)
      0 0 0 s.utxos spent F' (startOwn D U b.txs.val.length) 0 out.regs out.mem

/-- The room for the two blocks. -/
def frameRoom (count : Nat) : Nat := units (296 * count) + units (24 * (count - 1))

/-- The function enters the loop. -/
theorem startFrame (site : ConnectSite B K r pow s b e rest n c t F m)
    (tools : EarlyTools B lib m) (all : ∃ k, V.room (r 14) m (k + total))
    (few : spent + frameRoom b.txs.val.length ≤ total) (some : 0 < b.txs.val.length)
    (many : 296 * b.txs.val.length ≤ largeLimit) (regs : EarlyRegs r u)
    (held : HeightHeld r c y rest u heap) (now : EarlyOpen site lib cell x spent F' [] heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1202#64, u, heap⟩
      (AtLoop site lib cell (spent + frameRoom b.txs.val.length)) := by
  unfold frameRoom at few ⊢
  refine (connectMask site tools regs held.1 held.2 now).bind ?_
  rintro ⟨_, u, heap⟩ ⟨rfl, regs, ⟨held, u8, u10, locks⟩, F', now⟩
  refine (connectTimes site tools regs held u8 u10 locks now).bind ?_
  rintro ⟨_, u, heap⟩ ⟨rfl, regs, ⟨held, flags, locks⟩, F', now⟩
  refine (connectHeaders site regs held flags locks now).bind ?_
  rintro ⟨_, u, heap⟩ ⟨rfl, ⟨regs, idle⟩, words, -, F', now⟩
  refine (connectData site tools all (by omega) some many regs idle words now).bind ?_
  rintro ⟨_, u, heap⟩ ⟨D, rfl, ⟨regs, idle⟩, words, ⟨u8, u10, block⟩, F', now⟩
  refine (clearStart site regs idle words u8 u10 block some now).bind ?_
  rintro ⟨_, u, heap⟩ now
  obtain rfl := now.1
  refine (clearRest site some many now).bind ?_
  rintro ⟨_, u, heap⟩ now
  obtain rfl := now.1
  refine (undoStart tools some many now).bind ?_
  rintro ⟨_, u, heap⟩ ⟨v, now⟩
  obtain rfl := now.1
  refine (undoTest some many now).bind ?_
  rintro ⟨_, u, heap⟩ (⟨more, now⟩ | now)
  · obtain rfl := now.1
    refine (undoAsk tools all (by omega) many more now).bind ?_
    rintro ⟨_, u, heap⟩ ⟨U, now⟩
    obtain rfl := now.1
    refine (runStart some many now).mono ?_
    rintro out ⟨at_, ready, F', state⟩
    exact ⟨v, F', D, U, at_, ready, state.less (by omega)⟩
  · obtain rfl := now.1
    refine (runStart some many now).mono ?_
    rintro out ⟨at_, ready, F', state⟩
    exact ⟨v, F', D, 0#64, at_, ready, state.less (by omega)⟩

end BtcLean.Impl.ISA.RV64.Chain
