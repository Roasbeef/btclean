import BtcLean.Impl.ISA.RV64.Chain.Tip.TipPlace
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyFrame

/-!
  # The registers and variables of `ConnectTip` on x86-64

  Checked claims:
  * `ApplyKept.copied`: a call keeps them once the program has the block.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain (TipPlace)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What stays the same across the calls of the program once it has the block of the entry `e` at
`b`. The references to the block are counted at `t`. -/
structure ApplyKept (K : ChainPlace) (T : TipPlace) (r : Nat → Word) (e b t : Word)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame pointer. -/
  frame : u 5 = r 4 - 8#64
  /-- The entry. -/
  entry : u 12 = e
  /-- The verdict. -/
  verdict : u 13 = T.verdict
  /-- The record that counts the references. -/
  count : u 3 = t
  /-- The direction flag. -/
  forward : Forward u
  /-- The `Chainstate`. -/
  state : readLE heap (r 4 - 1424#64) 8 = K.state
  /-- The list of connected blocks. -/
  trace : readLE heap (r 4 - 1456#64) 8 = T.trace
  /-- The pool for the transactions of disconnected blocks. -/
  pool : readLE heap (r 4 - 1464#64) 8 = T.pool
  /-- The block. -/
  block : readLE heap (r 4 - 1432#64) 8 = b

/-- A call keeps them. -/
theorem ApplyKept.copied {K : ChainPlace} {T : TipPlace} {r u q : Nat → Word} {e b t : Word}
    {mid heap : Memory} (h : ApplyKept K T r e b t u mid) (saves : Keeps saved q u)
    (df : Forward q) (copy : Copy mid heap (r 4 - 1480#64) (r 4 - 1480#64) 64) :
    ApplyKept K T r e b t q heap := by
  obtain ⟨u5, u12, u13, u3, _, one, two, three, four⟩ := h
  exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, df, by x_fact, by x_fact, by x_fact,
    by x_fact⟩

/-- Other registers with the same values in the registers of `ApplyKept`. -/
theorem ApplyKept.moved {K : ChainPlace} {T : TipPlace} {r u q : Nat → Word} {e b t : Word}
    {mid : Memory} (h : ApplyKept K T r e b t u mid) (same : Keeps [3, 5, 12, 13, 48] q u) :
    ApplyKept K T r e b t q mid := by
  obtain ⟨u5, u12, u13, u3, df, one, two, three, four⟩ := h
  exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, one, two, three, four⟩

end BtcLean.Impl.ISA.X86.Chain
