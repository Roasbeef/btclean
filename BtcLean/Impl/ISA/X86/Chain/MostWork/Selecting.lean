import BtcLean.Impl.ISA.X86.Chain.MostWork.Choosing
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.Tips.ChainCode

/-!
  # The state during the choice of the best chain in Core on x86-64

  Checked claims:
  * `SelectSaved.copied`: the saved registers survive a step that keeps the frame.
  * `Selecting.quiet`: a step that uses the free part of the stack changes nothing.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ChainPlace ChainView changes_copy fixed_copy)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The code, the saved registers, the copy of the guard, and the addresses of the set of
candidates. -/
def SelectSaved (p : Permissions) (K : ChainPlace) (fs : Word) (r : Nat → Word)
    (m heap : Memory) : Prop :=
  ChainCode p heap ∧ readLE heap (r 4) 8 = readLE m (r 4) 8 ∧
    readLE heap (r 4 - 8#64) 8 = r 15 ∧ readLE heap (r 4 - 16#64) 8 = r 14 ∧
    readLE heap (r 4 - 24#64) 8 = r 13 ∧ readLE heap (r 4 - 32#64) 8 = r 12 ∧
    readLE heap (r 4 - 40#64) 8 = r 5 ∧ readLE heap (r 4 - 48#64) 8 = r 3 ∧
    readLE heap (r 4 - 64#64) 8 = readLE heap (fs + 40#64) 8 ∧
    readLE heap (r 4 - 152#64) 8 = K.state + 160#64 ∧
    readLE heap (r 4 - 160#64) 8 = K.state + 152#64

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {K : ChainPlace}
  {V V' : ChainView} {r : Nat → Word} {m mid heap : Memory} {b : Word × Nat} {c : Nat}

/-- They survive a step that keeps the frame. -/
theorem SelectSaved.copied (saved : SelectSaved p K fs r m mid) (host : Host p lib fs)
    (same : Frozen (user p) mid heap) (top : Copy mid heap (r 4 - 64#64) (r 4 - 64#64) 72)
    (slots : Copy mid heap (r 4 - 160#64) (r 4 - 160#64) 16) : SelectSaved p K fs r m heap := by
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg, first, set⟩ := saved
  have guard := fixed_copy (p := user p) same host.guardFixed
  exact ⟨code.frozen same, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact, by x_fact, by x_fact, by x_fact⟩

/-- The stack of the function and of the functions that it calls, with the return address. -/
abbrev selectStack (r : Nat → Word) : Word × Nat := (r 4 - 4456#64, 4464)

/-- The memory was `m` at the start, with the state `V`. Now it has the state `V'`, and the
program has requested at most `c` blocks. -/
structure Selecting (p : Permissions) (H : Heap (UserData p)) (fs : Word) (K : ChainPlace)
    (V : ChainView) (r : Nat → Word) (m : Memory) (V' : ChainView) (c : Nat)
    (heap : Memory) : Prop extends Choosing (user p) H (selectStack r) K V m V' c heap where
  /-- The frame. -/
  saved : SelectSaved p K fs r m heap

/-- A step that uses the free part of the stack changes nothing. -/
theorem Selecting.quiet (h : Selecting p H fs K V r m V' c mid) (host : Host p lib fs)
    (step : Changes [b] mid heap) (same : Frozen (user p) mid heap)
    (part : Part b (selectStack r)) (top : Apart b (r 4 - 64#64, 72))
    (slots : Apart b (r 4 - 160#64, 16)) : Selecting p H fs K V r m V' c heap :=
  { h.toChoosing.quiet step part same with
    saved := h.saved.copied host same (changes_copy step (List.forall_mem_singleton.mpr top))
      (changes_copy step (List.forall_mem_singleton.mpr slots)) }

end BtcLean.Impl.ISA.X86.Chain
