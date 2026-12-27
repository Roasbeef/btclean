import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyState
import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
# The registers of `ConnectBlock` before its loop

Checked claims:

* `EarlyRegs.after`: the registers survive code that keeps them.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {r u w : Nat → Word}

/-- The registers that hold the stack pointer and arguments. -/
structure EarlyRegs (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 3120#64
  /-- The view. -/
  u9 : u 9 = r 14
  /-- The block. -/
  u24 : u 24 = r 11
  /-- The entry of the block in the index. -/
  u26 : u 26 = r 13
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r

/-- The registers that code before the loop must keep. -/
abbrev earlyKept : List Nat := [2, 3, 4, 9, 24, 26]

/-- The registers survive code that keeps them. -/
theorem EarlyRegs.after (h : EarlyRegs r u) (kept : Keeps earlyKept w u) : EarlyRegs r w where
  u2 := (kept 2 (by decide)).trans h.u2
  u9 := (kept 9 (by decide)).trans h.u9
  u24 := (kept 24 (by decide)).trans h.u24
  u26 := (kept 26 (by decide)).trans h.u26
  kept k mem := (kept k (by revert k; decide)).trans (h.kept k mem)

/-- The function is at the offset `o` before its loop. The claim `hold` is about the registers and
the memory there. -/
def EarlyAt (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word)
    (K : ScriptCaches p H) (S F : List (Word × Nat)) (m : Memory) (coins : UtxoSet) (o : Word)
    (spent : Nat) (G : List (Word × Nat)) (hold : (Nat → Word) → Memory → Prop) : State → Prop :=
  Reached (coreRV64ConnectBlockBase + o) fun u heap => EarlyRegs r u ∧ hold u heap ∧
    ∃ F', EarlyState V lib cell r K S F m coins spent F' G heap

end BtcLean.Impl.ISA.RV64.Chain
