import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # Numbers in the read-only data of Core on x86-64

  Checked claims:
  * `Literal.frozen`: the number stays the same.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

/-- The binary has the number `v` at `a`, and the program never writes it. -/
structure Literal (p : Permissions) (a v : Word) (m : Memory) : Prop where
  /-- The number can be read. -/
  shown : Shown (reads p) 8 (a, 8)
  /-- It is never written. -/
  fixed : Fixed (writes p) (a, 8)
  /-- Its value. -/
  value : readLE m a 8 = v

/-- The number stays the same. -/
theorem Literal.frozen {p : Permissions} {a v : Word} {m heap : Memory} (h : Literal p a v m)
    (keep : Frozen (user p) m heap) : Literal p a v heap :=
  { h with value := (read_agree fun x hit => keep x (h.fixed x hit)).trans h.value }

end BtcLean.Impl.ISA.X86.Parse
