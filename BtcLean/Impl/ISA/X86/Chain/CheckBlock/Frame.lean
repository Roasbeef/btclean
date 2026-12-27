import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Halted
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Site
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Wish
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
  # The frame of CheckBlock in Core on x86-64

  `CheckBlock` makes the checks of a block that need no other data. It returns true, or
  it records a rejection in the state and returns false. A flag in the block remembers
  that the block has passed all checks.

  Checked claims:
  * `leave`: the function returns the value of R14.
  * `Stage.store`: the function changes a part of its stack.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (FreshState Since taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m mid heap : Memory}
  {r u : Nat → Word} {fs v : Word} {params : PowParams} {b : BtcLean.Block} {g : Flags}
  {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The function returns the value of R14. -/
theorem leave (host : Host p lib fs) (site : Site p H params b r m)
    (saved : InsertSaved p fs r m heap) (u4 : u 4 = r 4 - 344#64) (u14 : u 14 = v)
    (df : Forward u)
    (next : ∀ q g, q 0 = (v.setWidth 32).setWidth 64 → q 4 = r 4 + 8#64 →
      Keeps Wide.saved q r → Forward q → Leads p lib ⟨readLE m (r 4) 8, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 64#64, u, g, heap, fs⟩ post := by
  have link := site.link
  have stack := site.stack
  have top := site.top
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .checkBlock
  x_run code'
  x_run code'
  refine next _ _ ?_ ?_ ?_ ?_
  · x_fact
  · x_fact
  · x_keeps
  · x_fact

/-- The function changes a part of its stack. -/
theorem Stage.store {c : Nat} {S : List (Word × Nat)} (stage : Stage p H fs c r m u heap)
    (site : Site p H params b r m) (stores : Changes S heap mid)
    (inside : ∀ q ∈ S, Part q (r 4 - 16744#64, 16744)) :
    Since H [] (ranges r) c m mid ∧ FreshState (user p) H (r 6) mid := by
  have step : Since H [] S 0 heap mid := .changes stores fun q mem =>
    taken_part (stage.step.owned site.stackTaken) ((inside q mem).trans (.head (by decide)))
  exact ⟨stage.step.trans (d := 0) step (by simp) fun q mem => .inl ⟨_, by simp, inside q mem⟩,
    stage.fresh.since step fun q mem =>
      site.stateGap.mono ((inside q mem).trans (.head (by decide)))⟩

/-- The transactions of the block are in registers and on the stack. There are `n`. -/
structure Ends (r : Nat → Word) (m : Memory) (n : Nat) (u : Nat → Word) (heap : Memory) :
    Prop where
  /-- The end of the pointers. -/
  u15 : u 15 = readLE m (r 7 + 88#64) 8
  /-- The first pointer. -/
  first : readLE heap (r 4 - 336#64) 8 = readLE m (r 7 + 80#64) 8
  /-- The number of transactions. -/
  count : readLE heap (r 4 - 320#64) 8 = BitVec.ofNat 64 n
  /-- The size of the pointers. -/
  size : readLE heap (r 4 - 304#64) 8 = BitVec.ofNat 64 (16 * n)

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
