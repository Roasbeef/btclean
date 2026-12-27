import BtcLean.Impl.ISA.RV64.Parse.ParseHost
import BtcLean.Impl.ISA.RV64.Parse.ReaderSite

/-!
  # The failures of Core's transaction reader on RV64

  Checked claims:
  * `txShort`: the code for a witness item with too few bytes throws.
  * `txUnknown`: so does the code for unknown optional data.
  * `txEmpty`: so does the code for witnesses without data.
  * `txNoTime`: so does the code for a missing lock time.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v : Word}
  {m : Memory} {r u : Nat → Word}

set_option maxRecDepth 65536 in
/-- The end of the data in a witness item. -/
theorem txShort (env : ParseHost p lib H cell kind v m)
    (stack : Owned p.readable p.writable 16 (r 2 - 4992#64, 4992))
    (stackTaken : H.Owned m (r 2 - 4992#64) 4992) (room : Room H m (failRoom + 1))
    (u2 : u 2 = r 2 - 368#64) :
    Leads p lib ⟨coreRV64ReadTxBase + 1818#64, u, m⟩ Thrown := by
  have ⟨host, fail, _, code, _, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  rv_fail .readTx using code fail from stackTaken, room
  exact thrown

set_option maxRecDepth 65536 in
/-- Optional data that is not known. -/
theorem txUnknown (env : ParseHost p lib H cell kind v m)
    (stack : Owned p.readable p.writable 16 (r 2 - 4992#64, 4992))
    (stackTaken : H.Owned m (r 2 - 4992#64) 4992) (room : Room H m (failRoom + 1))
    (u2 : u 2 = r 2 - 368#64) :
    Leads p lib ⟨coreRV64ReadTxBase + 1616#64, u, m⟩ Thrown := by
  have ⟨host, fail, _, code, _, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  rv_fail .readTx using code fail from stackTaken, room
  exact thrown

set_option maxRecDepth 65536 in
/-- Witness stacks without items. -/
theorem txEmpty (env : ParseHost p lib H cell kind v m)
    (stack : Owned p.readable p.writable 16 (r 2 - 4992#64, 4992))
    (stackTaken : H.Owned m (r 2 - 4992#64) 4992) (room : Room H m (failRoom + 1))
    (u2 : u 2 = r 2 - 368#64) :
    Leads p lib ⟨coreRV64ReadTxBase + 1696#64, u, m⟩ Thrown := by
  have ⟨host, fail, _, code, _, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  rv_fail .readTx using code fail from stackTaken, room
  exact thrown

set_option maxRecDepth 65536 in
/-- The end of the data in the lock time. -/
theorem txNoTime (env : ParseHost p lib H cell kind v m)
    (stack : Owned p.readable p.writable 16 (r 2 - 4992#64, 4992))
    (stackTaken : H.Owned m (r 2 - 4992#64) 4992) (room : Room H m (failRoom + 1))
    (u2 : u 2 = r 2 - 368#64) :
    Leads p lib ⟨coreRV64ReadTxBase + 1894#64, u, m⟩ Thrown := by
  have ⟨host, fail, _, code, _, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  rv_fail .readTx using code fail from stackTaken, room
  exact thrown

end BtcLean.Impl.ISA.RV64.Parse
