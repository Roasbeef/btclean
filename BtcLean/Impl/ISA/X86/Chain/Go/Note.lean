import BtcLean.Impl.ISA.RV64.Chain.Go.Note
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # Facts about a memory in the middle of a run on x86-64

  Checked claims:
  * `leads_note`: a fact about the current memory joins the hypotheses. The tactics rewrite it
    at the next call like the other facts about the memory.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Wide

/-- A fact about the current memory joins the hypotheses. -/
theorem leads_note {G : Program} {pc fs : Word} {r : Nat → Word} {f : Flags} {m : Memory}
    {post : State → Prop} (claim : Memory → Prop) (h : claim m)
    (next : claim m → Leads G.p G.lib ⟨pc, r, f, m, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, f, m, fs⟩ post := next h

end BtcLean.Impl.ISA.X86.Go
