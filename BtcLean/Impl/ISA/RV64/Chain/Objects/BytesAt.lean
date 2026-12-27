import BtcLean.Impl.ISA.RV64.Chain.Objects.Given

/-!
  # A string of bytes in memory

  Checked claims:
  * `BytesAt.frozen`: the string survives changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {m heap : Memory} {a : Word} {bytes : List UInt8}

/-- The bytes at `a` in a range that the program only reads. -/
structure BytesAt (p : Permissions) (a : Word) (bytes : List UInt8) (m : Memory) : Prop where
  /-- The range. -/
  given : Given p 1 (a, bytes.length)
  /-- It ends below the last address. -/
  room : a.toNat + bytes.length < 2 ^ 64
  /-- The contents. -/
  same : Spells a bytes m

/-- The bytes survive changes of writable bytes. -/
theorem BytesAt.frozen (h : BytesAt p a bytes m) (keep : Frozen p m heap) :
    BytesAt p a bytes heap :=
  { h with same := fun i lt => (h.given.byte keep lt).trans (h.same i lt) }

end BtcLean.Impl.ISA.RV64.Chain
