import BtcLean.Impl.ISA.RV64.Parse.Parsed

/-!
  # A pause with new names for the registers and the memory on RV64

  Checked claims:
  * `leads_held`: it is enough to know some facts about the current state.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open Chain Wide

/-- Continue with some facts about the registers and the memory only. -/
theorem leads_held {p : Permissions} {lib : Library} {pc : Word} {r : Nat → Word} {m : Memory}
    {post : State → Prop} {known : (Nat → Word) → Memory → Prop} (h : known r m)
    (k : ∀ w heap, known w heap → Leads p lib ⟨pc, w, heap⟩ post) :
    Leads p lib ⟨pc, r, m⟩ post := k r m h

end BtcLean.Impl.ISA.RV64.Parse
