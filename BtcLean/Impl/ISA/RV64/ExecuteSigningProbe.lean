import BtcLean.Impl.ISA.RV64.ExecuteSigningCache

/-!
  # The first RV64 assertion-cache probe

  Checked claims:
  * The two loads read the actual digest-type hash and cache mask.
  * The empty mask selects the first key, which is zero.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The linked loads retrieve the type hash and cache mask. -/
theorem driverMask (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (hash : DataAccess p.readable (btcdRV64HashITabBase + 16) 4)
    (read : DataAccess p.readable btcdRV64EmptyAssertCache 8)
    (base : r 5 = btcdRV64EmptyAssertCache) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 112, r, m⟩ (fun t =>
      t.pc = btcdRV64DoubleHashRawBase + 124 ∧
      t.regs 6 = readLE m (btcdRV64HashITabBase + 16) 4 ∧
      t.regs 7 = readLE m btcdRV64EmptyAssertCache 8 ∧
      t.regs 5 = btcdRV64EmptyAssertCache ∧ t.regs 10 = r 10 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped 124
  rw [base]
  exact ⟨hash, read, _, .refl, rfl, rfl, rfl, base, rfl, rfl, rfl, rfl⟩

/-- An empty mask reads key zero from the first probe and skips the
cache-hit case before the driver's explicit miss branch. -/
theorem driverProbe (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (read : DataAccess p.readable (btcdRV64EmptyAssertCache + 8) 8)
    (empty : readLE m (btcdRV64EmptyAssertCache + 8) 8 = 0)
    (base : r 5 = btcdRV64EmptyAssertCache) (mask : r 7 = 0) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 124, r, m⟩ (fun t =>
      t.pc = btcdRV64DoubleHashRawBase + 148 ∧ t.regs 9 = 0 ∧
      t.regs 11 = btcdRV64ShaDigestPointerTypeBase ∧ t.regs 10 = r 10 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  rw [mask, base]
  rw [show (r 6 &&& 0) <<< 4 = (0 : Word) by bv_decide,
    show 0 + (8 + btcdRV64EmptyAssertCache) = btcdRV64EmptyAssertCache + 8 by decide, empty]
  exact ⟨read, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
