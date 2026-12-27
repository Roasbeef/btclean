import BtcLean.Impl.ISA.RV64.WideTactic

/-!
# A name for the registers in front of a call

After a long stretch of code the registers are a long term. A proof can give them a
name, prove the few facts that the call needs, and forget the term.

Checked claims:

* `name_regs`: a proof can use a name for the registers.
* `leads_known`: a proof may forget the exact registers.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open Wide

variable {p : Permissions} {lib : Library} {r : Nat → Word} {m : Memory}

/-- A name for the registers. -/
theorem name_regs {pc : Word} {post : State → Prop}
    (k : ∀ w, w = r → Leads p lib ⟨pc, w, m⟩ post) : Leads p lib ⟨pc, r, m⟩ post := k r rfl

/-- Replace the registers by variables of which only the listed facts are known. -/
theorem leads_known {known : (Nat → Word) → Prop} {pc : Word} {post : State → Prop} (now : known r)
    (k : ∀ q, known q → Leads p lib ⟨pc, q, m⟩ post) : Leads p lib ⟨pc, r, m⟩ post :=
  k r now

end BtcLean.Impl.ISA.RV64.Chain
