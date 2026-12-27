import BtcLean.Impl.ISA.LibraryConfined
import BtcLean.Impl.ISA.RV64.Unwritten

/-!
  # Replies on the full memory behind a view

  Checked claims:
  * A library whose replies change only writable bytes also answers a call on
    the view without some ranges. The same reply works on the full memory and
    leaves the hidden ranges alone.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Memory State Word)

variable {q : Permissions} {rs : List (Word × Nat)} {blank : Memory} {s : State} {lib : Library}

/-- The relation between a call and a reply that changes only writable
bytes. -/
abbrev Permissions.Keeps (p : Permissions) (s t : State) : Prop := p.Unwritten s.mem t.mem

/-- A reply on the view is the view of a reply on the full memory. -/
theorem confined_unhide (live : lib.Confined q.Keeps) (blind : q.Blind rs)
    (ready : lib.ready (hidden rs blank s)) :
    ∃ t, lib.reply (hidden rs blank s) (hidden rs blank t) ∧ q.Keeps s t := by
  obtain ⟨t, reply, keep⟩ := live _ ready
  let full : Memory := fun x => if Outside rs x then t.mem x else s.mem x
  refine ⟨{ t with mem := full }, ?_, fun x no => ?_⟩
  · have same : hidden rs blank { t with mem := full } = t := by
      refine congrArg (State.mk t.pc t.regs) (funext fun x => ?_)
      by_cases out : Outside rs x
      · exact (hide_changes x out).trans (ite_eq_left out)
      · exact (hide_inside out).trans
          ((keep x fun yes => out (blind.writable x yes)).trans (hide_inside out)).symm
    rwa [same]
  · by_cases out : Outside rs x
    · exact (ite_eq_left out).trans ((keep x no).trans (hide_changes x out))
    · exact ite_eq_right out

end BtcLean.Impl.ISA.RV64
