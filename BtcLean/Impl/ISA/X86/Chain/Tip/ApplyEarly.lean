import BtcLean.Impl.ISA.RV64.Chain.Tip.TipPlace
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyFrame

/-!
  # The registers of `ConnectTip` before it has the block, on x86-64

  Checked claims:
  * `ApplyEarly.copied`: a call keeps them.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain (TipPlace)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What stays the same across the calls of the program before it has the block of the entry `e`.
The register 3 has the address of the pointer of the caller to this block. -/
structure ApplyEarly (K : ChainPlace) (T : TipPlace) (r : Nat → Word) (e : Word)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame pointer. -/
  frame : u 5 = r 4 - 8#64
  /-- The entry. -/
  entry : u 12 = e
  /-- The verdict. -/
  verdict : u 13 = T.verdict
  /-- The pointer of the caller. -/
  caller : u 3 = r 1
  /-- The direction flag. -/
  forward : Forward u
  /-- The `Chainstate`. -/
  state : readLE heap (r 4 - 1424#64) 8 = K.state
  /-- The list of connected blocks. -/
  trace : readLE heap (r 4 - 1456#64) 8 = T.trace
  /-- The pool for the transactions of disconnected blocks. -/
  pool : readLE heap (r 4 - 1464#64) 8 = T.pool

/-- A call or a step of the program that keeps the registers of the frame and the variables
keeps them. -/
theorem ApplyEarly.copied {K : ChainPlace} {T : TipPlace} {r u q : Nat → Word} {e : Word}
    {mid heap : Memory} (h : ApplyEarly K T r e u mid) (same : Keeps [3, 5, 12, 13] q u)
    (df : Forward q) (copy : Copy mid heap (r 4 - 1480#64) (r 4 - 1480#64) 64) :
    ApplyEarly K T r e q heap := by
  obtain ⟨u5, u12, u13, u3, _, one, two, three⟩ := h
  exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, df, by x_fact, by x_fact, by x_fact⟩

end BtcLean.Impl.ISA.X86.Chain
