import BtcLean.Impl.ISA.RV64.Chain.Objects.Given

/-!
  # Bytes that the program does not write any more on RV64

  An object can be written while the program builds it. Later functions only
  read it. For them the object is no part of the memory that may change.

  Checked claims:
  * `Owned.sealed`, `Owned.unsealed`: other memory can still be used.
  * `Given.sealed`, `given_sealed`: the program never writes the bytes of the
    object, nor those that it did not write before.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic

/-- The same access without stores to the ranges `S`. -/
def Permissions.sealed (p : Permissions) (S : List (Word × Nat)) : Permissions where
  executable := p.executable
  readable := p.readable
  writable a := p.writable a ∧ Outside S a
  protectedCode a run write := p.protectedCode a run write.1

namespace Chain

open Wide

variable {p : Permissions} {S : List (Word × Nat)} {al : Nat} {r s : Word × Nat}
  {m heap : Btcd.RiscV.Memory}

/-- Other memory can still be used. -/
theorem _root_.BtcLean.Impl.ISA.Symbolic.Owned.sealed (own : Owned p.readable p.writable al r)
    (gap : ∀ s ∈ S, Apart s r) : Owned (p.sealed S).readable (p.sealed S).writable al r :=
  ⟨own.toShown, own.write.1, fun i lt => ⟨own.write.2 i lt, outside_iff.mpr fun s mem hit =>
    gap s mem _ hit (hits_offset lt)⟩⟩

/-- What the program may still use, it could use before. -/
theorem _root_.BtcLean.Impl.ISA.Symbolic.Owned.unsealed
    (own : Owned (p.sealed S).readable (p.sealed S).writable al r) :
    Owned p.readable p.writable al r :=
  ⟨own.toShown, own.write.1, fun i lt => (own.write.2 i lt).1⟩

/-- Bytes that were never written stay so. -/
theorem Given.sealed (given : Given p al r) : Given (p.sealed S) al r :=
  ⟨given.shown, fun x hit write => given.fixed x hit write.1⟩

/-- The program never writes the ranges. -/
theorem given_sealed (shown : Shown p.readable al r) (mem : s ∈ S) (part : Part r s) :
    Given (p.sealed S) al r :=
  ⟨shown, fun x hit write => outside_iff.mp write.2 s mem (part x hit)⟩

end Chain

end BtcLean.Impl.ISA.RV64
