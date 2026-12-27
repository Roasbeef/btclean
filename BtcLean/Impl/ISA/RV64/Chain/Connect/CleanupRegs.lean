import BtcLean.Impl.ISA.RV64.Chain.Connect.EndOpen

/-!
# The registers of `ConnectBlock` when it returns its memory

Near the end the function uses the registers of the view and of the block for other values. From
then on the proof needs the stack pointer only.

Checked claims:

* `EarlyRegs.cleanup`: the registers before are of this kind too.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u w : Nat → Word} {cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F : List (Word × Nat)} {m : Memory}

/-- The stack pointer of the function, and the registers that it never touches. -/
structure CleanupRegs (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 3120#64
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r

/-- The registers before are of this kind too. -/
theorem EarlyRegs.cleanup (h : EarlyRegs r u) : CleanupRegs r u := ⟨h.u2, h.kept⟩

/-- The registers survive code that keeps the stack pointer and the other two. -/
theorem CleanupRegs.after (h : CleanupRegs r u) (kept : Keeps [2, 3, 4] w u) : CleanupRegs r w where
  u2 := (kept 2 (by decide)).trans h.u2
  kept k mem := (kept k (by revert k; decide)).trans (h.kept k mem)

/-- The function is at the offset `off` near its end. The claim `hold` is about the registers and
the memory there. -/
def CleanupAt (site : ConnectSite B K r pow s b e rest n c t F m) (lib : Library) (cell : Word)
    (x : Option Hash256) (coins : UtxoSet) (spent : Nat) (o : RunOwn) (len : Nat) (off : Word)
    (hold : (Nat → Word) → Memory → Prop) : State → Prop :=
  Reached (coreRV64ConnectBlockBase + off) fun u heap => CleanupRegs r u ∧ hold u heap ∧
    ∃ F', EndOpen site lib cell x coins spent F' o len heap

end BtcLean.Impl.ISA.RV64.Chain
