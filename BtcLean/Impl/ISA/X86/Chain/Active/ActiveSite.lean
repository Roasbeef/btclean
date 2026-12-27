import BtcLean.Impl.ISA.RV64.Chain.MostWork.SelectionAt
import BtcLean.Impl.ISA.BlockImages.CoreActiveAMD64
import BtcLean.Impl.ISA.X86.Chain.Active.MainLock

/-!
  # The active chain state and the lock beside the chain selection of Core on x86-64

  Checked claims:
  * `ActiveSite.quiet`: these facts hold while the program uses the stack.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ChainPlace ChainView Since changes_copy selectionParts)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The `Chainstate` of the state `K` is the active one. The program can take the lock `cs_main`,
which is outside the memory of the chain selection. -/
structure ActiveSite (p : Permissions) (lib : Library) {ok : Word → Prop} (H : Heap ok)
    (S : Word × Nat) (K : ChainPlace) (V : ChainView) (m : Memory) : Prop where
  /-- The code of the chain activation. -/
  code : Linked p CoreActiveAMD64.image m
  /-- The lock and its functions. -/
  lock : MainLock p lib
  /-- The lock is in use. -/
  taken : H.Owned m mainLock 40
  /-- It is outside the memory of the chain selection. -/
  off : ∀ q ∈ selectionParts S K V, Apart (mainLock, 40) q
  /-- The program may read the pointer to the active `Chainstate`. -/
  shown : Shown (reads p) 8 (K.chainman + 16#64, 8)
  /-- The pointer is not on the stack. -/
  above : Apart S (K.chainman + 16#64, 8)
  /-- It is not a part of the lock. -/
  beside : Apart (mainLock, 40) (K.chainman + 16#64, 8)
  /-- The pointer. -/
  value : readLE m (K.chainman + 16#64) 8 = K.state
  /-- It is not null. -/
  alive : K.state ≠ 0#64

variable {p : Permissions} {lib : Library} {ok : Word → Prop} {H : Heap ok} {S W : Word × Nat}
  {K : ChainPlace} {V : ChainView} {m heap : Memory}

/-- These facts hold while the program uses the part `W` of the stack. -/
theorem ActiveSite.quiet (h : ActiveSite p lib H S K V m) (step : Changes [W] m heap)
    (same : Frozen (user p) m heap) (part : Part W S) (own : H.Owned m W.1 W.2) :
    ActiveSite p lib H S K V heap := by
  have since : Since H [] [W] 0 m heap := .changes step (List.forall_mem_singleton.mpr own)
  have copy : Copy m heap (K.chainman + 16#64) (K.chainman + 16#64) 8 := changes_copy step
    (List.forall_mem_singleton.mpr (h.above.mono part))
  have old := h.value
  exact { h with
    code := h.code.frozen same
    taken := since.owned h.taken
    value := by x_fact }

end BtcLean.Impl.ISA.X86.Chain
