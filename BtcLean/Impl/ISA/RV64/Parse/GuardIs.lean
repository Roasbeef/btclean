import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
  # The value of the stack guard on RV64

  A function copies the guard into its frame and compares the copy before it
  returns. The guard keeps one value during the whole call.

  Checked claims:
  * The value survives every change of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

/-- The guard at `cell` has the value `v`, and the program never writes it. -/
structure GuardIs (p : Permissions) (cell v : Word) (m : Memory) : Prop where
  /-- The guard is never written. -/
  fixed : Fixed p.writable (cell, 8)
  /-- The value. -/
  value : readLE m cell 8 = v

/-- The value survives changes of writable bytes. -/
theorem GuardIs.frozen {p : Permissions} {cell v : Word} {m heap : Memory}
    (h : GuardIs p cell v m) (keep : Frozen p m heap) : GuardIs p cell v heap :=
  ⟨h.fixed, (read_agree fun x hit => keep x (h.fixed x hit)).trans h.value⟩

/-- The guard has a value. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Chain.Host.guardIs {p : Permissions} {lib : Library}
    {cell : Word} {m : Memory} (h : Host p lib cell m) :
    ∃ v, GuardIs p cell v m := ⟨_, h.guardFixed, rfl⟩

end BtcLean.Impl.ISA.RV64.Parse
