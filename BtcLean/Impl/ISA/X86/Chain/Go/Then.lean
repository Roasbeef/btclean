import BtcLean.Impl.ISA.X86.Chain.Go.PoolMeet

/-!
  # Runs in two parts on x86-64

  Checked claims:
  * `leads_then`: a run reaches an address and goes on from there.
  * `leads_name`: the rest of a run needs only some facts about the memory.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open Wide

variable {G : Program} {pc at_ fs : Word} {r : Nat → Word} {g : Flags} {m : Memory}
  {out : (Nat → Word) → Memory → Prop} {post : State → Prop}

/-- A run reaches the address `at_`. It goes on with the facts `out`, and the code has stayed. -/
theorem leads_then (path : Leads G.p G.lib ⟨pc, r, g, m, fs⟩ fun t =>
      t.pc = at_ ∧ t.fsBase = fs ∧ out t.regs t.mem)
    (next : ∀ q g' heap, out q heap → Frozen (user G.p) m heap →
      Leads G.p G.lib ⟨at_, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, g, m, fs⟩ post := by
  refine (path.frozen G.keep).bind fun t both => ?_
  obtain ⟨⟨at_, tls, out⟩, frozen⟩ := both
  obtain ⟨_, q, g', heap, seg⟩ := t
  change seg = fs at tls
  subst at_ tls
  exact next q g' heap out frozen

/-- The rest of a run needs only the facts `claim` about the memory. -/
theorem leads_name (claim : Memory → Prop) (h : claim m)
    (next : ∀ heap, claim heap → Leads G.p G.lib ⟨pc, r, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, g, m, fs⟩ post :=
  next m h

end BtcLean.Impl.ISA.X86.Go
