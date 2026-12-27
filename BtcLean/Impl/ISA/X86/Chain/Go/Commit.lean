import BtcLean.Impl.ISA.RV64.Chain.Go.Commit
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # Two parts of a run on x86-64

  Checked claims:
  * `leads_name`: the rest of a run needs only some facts about the memory.
  * `leads_then`: a run up to an address, and the rest of the run.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {m : Memory} {pc at_ fs : Word} {r : Nat → Word} {f : Flags}
  {out : (Nat → Word) → Memory → Prop} {post : State → Prop}

/-- The rest of the run relies only on this claim about the memory. -/
theorem leads_name (claim : Memory → Prop) (h : claim m)
    (next : ∀ heap, claim heap → Leads G.p G.lib ⟨pc, r, f, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, f, m, fs⟩ post := next m h

/-- The run up to the address `at_`, and the rest of the run. -/
theorem leads_then
    (path : Leads G.p G.lib ⟨pc, r, f, m, fs⟩ fun t =>
      t.pc = at_ ∧ t.fsBase = fs ∧ out t.regs t.mem)
    (next : ∀ q g heap, out q heap → Frozen (user G.p) m heap →
      Leads G.p G.lib ⟨at_, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, f, m, fs⟩ post := by
  refine (path.frozen G.keep).bind fun t both => ?_
  obtain ⟨⟨at_, tls, out⟩, frozen⟩ := both
  obtain ⟨_, q, g, heap, seg⟩ := t
  change seg = fs at tls
  subst at_ tls
  exact next q g heap out frozen

end BtcLean.Impl.ISA.X86.Go
