import BtcLean.Impl.ISA.RV64.Chain.Coins.Through
import BtcLean.Impl.ISA.X86.Chain.Coins.SpendCoin

/-!
# The call of `DisconnectBlock`

The stack that the call uses, and what holds of it at every step.

Checked claims:

* `copy_of_changes`: a range that a step does not write keeps its bytes.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {H : Heap (UserData p)} {m heap : Memory}

/-- A range that a step does not write keeps its bytes. -/
theorem copy_of_changes {w a : Word} {n k : Nat} (h : Changes [(w, n)] m heap)
    (gap : Apart (w, n) (a, k)) : Copy m heap a a k := fun _ lt =>
  h _ (outside_iff.mpr fun q mem hit => by
    obtain rfl := List.mem_singleton.mp mem
    exact gap _ hit (hits_offset lt))

/-- The stack that `DisconnectBlock` and its callees use. -/
def disconnectStack (r : Nat → Word) : Word × Nat := (r 4 - 66072#64, 66072)

/-- The part of the stack that lies below the frame of `DisconnectBlock`. -/
def calleeStack (r : Nat → Word) : Word × Nat := (r 4 - 66072#64, 65616)

/-- The part of the frame for the outpoint and the coin of the round. -/
def coinArea (r : Nat → Word) : Word × Nat := (r 4 - 168#64, 96)

/-- The facts of the call of `DisconnectBlock` that hold at every step. -/
structure Ground (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word)
    (F₀ : List (Word × Nat)) (m₀ : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m₀ (r 4) 8)
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (disconnectStack r)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  taken : H.Owned m₀ (r 4 - 66072#64) 66080
  /-- They are apart from the view. -/
  off : ∀ f ∈ F₀, Apart f (r 4 - 66072#64, 66080)

end BtcLean.Impl.ISA.X86.Chain
