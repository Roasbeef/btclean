import BtcLean.Impl.ISA.RV64.WideBlock

/-!
  # Two paths with the same rest

  Checked claims:
  * `leads_shared`: paths that meet without a store share the proof of the rest.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open Wide

variable {p : Permissions} {lib : Library} {post : State → Prop} {pc : Word} {r : Nat → Word}
  {m : Memory}

/-- The paths meet at the address `at_`. The registers satisfy `regs` there. -/
theorem leads_shared (at_ : Word) (regs : (Nat → Word) → Prop)
    (rest : ∀ u, regs u → Leads p lib ⟨at_, u, m⟩ post)
    (paths : (∀ u, regs u → Leads p lib ⟨at_, u, m⟩ post) → Leads p lib ⟨pc, r, m⟩ post) :
    Leads p lib ⟨pc, r, m⟩ post := paths rest

end BtcLean.Impl.ISA.RV64.Go
