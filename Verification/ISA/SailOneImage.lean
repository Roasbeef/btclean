import SailTrace
import BtcLean.Impl.ISA.RV64.Call

/-!
  # Pairing a checked client segment in a single RV64 image

  A client often resumes inside a wrapper and stays there until
  the next linked call. The one-image family gives that segment
  the same pairing rule as a multiple-image trace.

  Checked claims:
  * The restricted execution remains checked under the original policy.
  * Every step in the segment retires in Sail, including the call
    to the next aligned endpoint.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV

/-- Only the supplied pinned image can provide an instruction. -/
def singleImageFamily (base : Word) (code : Array (BitVec 8))
    (a : Word) (bytes : Array (BitVec 8)) : Prop :=
  a = base ∧ bytes = code

/-- Restricting fetches to a single text span leaves the original
data policy and every checked step intact. -/
theorem textWithin (p : Permissions) (base : Word) (len : Nat) :
    (withinText p base len).Within p :=
  ⟨fun _ h => h.1, fun _ h => h, fun _ h => h⟩

/-- A checked trace confined to one certified text image retires
in Sail whenever its last target address is halfword aligned. -/
theorem oneSegment {p : Permissions} {base : Word} {code : Array (BitVec 8)}
    {s t : State} {fuel : Nat} (cert : everyHalfword code 0 fuel = true)
    (ramOK : UserRAM p) (ex : TextAccess p base code.size)
    (mapped : Text.Mapped base code s.mem)
    (path : CheckedTrace (withinText p base code.size) s t)
    (even : t.pc.toNat % 2 = 0) :
    Relation.ReflTransGen (PairedIn p (singleImageFamily base code)) s t := by
  have gap : Gapped (singleImageFamily base code) := by
    rintro _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact .inl ⟨rfl, rfl⟩
  have loaded : Loaded p (singleImageFamily base code) s.mem := by
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨ex, mapped, fuel, cert⟩
  have sub : (withinText p base code.size).Within
      (withinImages p (singleImageFamily base code)) :=
    ⟨fun _ h => ⟨base, code, ⟨rfl, rfl⟩, h⟩, fun _ h => h, fun _ h => h⟩
  exact paired_segment ramOK gap loaded (path.mono sub) even

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.textWithin
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.oneSegment

end BtcLean.Impl.ISA.RV64.SailCheck
