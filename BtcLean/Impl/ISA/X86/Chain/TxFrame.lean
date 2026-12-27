import BtcLean.Impl.ISA.X86.Chain.TxFrame.TxSite
import BtcLean.Impl.ISA.X86.Chain.TxFrame.TxStage

/-!
  # The frame of CheckTransaction in Core on x86-64

  `CheckTransaction` makes the checks of a transaction that need no other data. It
  returns true, or it records a rejection in the state and returns false.

  Checked claims:
  * `txExit`: the function returns the low half of R13.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {fs : Word} {g : Flags} {tx : Tx} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The function returns the low half of R13. -/
theorem txExit (host : Host p lib fs) (site : TxSite p H tx r m)
    (saved : InsertSaved p fs r m heap) (regs : TxRegs r u)
    (next : ∀ q g, q 0 = ((u 13).setWidth 32).setWidth 64 → q 4 = r 4 + 8#64 →
      Keeps Wide.saved q r → Forward q → Leads p lib ⟨readLE m (r 4) 8, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 1038#64, u, g, heap, fs⟩ post := by
  have ⟨link, _, stack, top, _, _, _, _, _, _, _⟩ := site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨u4, u12, df⟩ := regs
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .checkTransaction
  x_run code'
  x_run code'
  refine next _ _ ?_ ?_ ?_ ?_
  · x_fact
  · x_fact
  · x_keeps
  · x_fact

/-- The ends of the two vectors are in registers. -/
structure TxEnds (r : Nat → Word) (m : Memory) (u : Nat → Word) : Prop where
  /-- The transaction. -/
  u5 : u 5 = r 7
  /-- The first input. -/
  u14 : u 14 = readLE m (r 7) 8
  /-- The end of the inputs. -/
  u3 : u 3 = readLE m (r 7 + 8#64) 8
  /-- The end of the outputs. -/
  u13 : u 13 = readLE m (r 7 + 32#64) 8

end BtcLean.Impl.ISA.X86.Chain
