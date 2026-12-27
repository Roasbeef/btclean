import BtcLean.Impl.ISA.X86.Chain.Go.Call

/-!
  # Paths that meet on x86-64

  Several branches of a function can jump to the same code.

  Checked claims:
  * `leads_shared`: the shared code is proved once for all registers that the paths can have.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Wide

variable {p : RV64.Permissions} {lib : Library} {post : State → Prop} {pc fs : Word}
  {r : Nat → Word} {f : Flags} {m : Memory}

/-- Prove the code at `at_` once for all registers with the claim. -/
theorem leads_shared (at_ : Word) (claim : (Nat → Word) → Memory → Prop)
    (rest : ∀ u g, claim u m → Leads p lib ⟨at_, u, g, m, fs⟩ post)
    (paths : (∀ u g, claim u m → Leads p lib ⟨at_, u, g, m, fs⟩ post) →
      Leads p lib ⟨pc, r, f, m, fs⟩ post) :
    Leads p lib ⟨pc, r, f, m, fs⟩ post := paths rest

end BtcLean.Impl.ISA.X86.Go
