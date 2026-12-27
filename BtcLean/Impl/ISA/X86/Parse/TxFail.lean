import BtcLean.Impl.ISA.RV64.Parse.FailLibrary
import BtcLean.Impl.ISA.RV64.Parse.Parsed
import BtcLean.Impl.ISA.X86.Parse.FailHost
import BtcLean.Impl.ISA.X86.Parse.ParseHost

/-!
  # The failures of the reader of a transaction on x86-64

  Besides the failures of the functions that it calls, the reader throws for
  data in the witness form that it does not know, for a witness form without
  witnesses and for a missing lock time.

  Checked claims:
  * `txUnknown`, `txEmpty`, `txNoTime`: each of these branches reaches
    `__cxa_throw`.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (taken_part)
open BtcLean.Impl.ISA.RV64.Parse (Room failRoom)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v : Word}
  {heap : Memory} {r u : Nat → Word} {g : Flags}

set_option maxRecDepth 65536 in
/-- Optional data that is not known. -/
theorem txUnknown (env : ParseHost p lib H fs kind v heap)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4920#64, 4928))
    (taken : H.Owned heap (r 4 - 4824#64) 4832) (room : Room H heap (failRoom + 1))
    (u4 : u 4 = r 4 - 312#64) (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxBase + 2374#64, u, g, heap, fs⟩ Thrown := by
  have ⟨host, fail, _, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨_, value⟩ := known
  x_fail .readTx using code fail from taken, room
  exact thrown

set_option maxRecDepth 65536 in
/-- A witness form without witnesses. -/
theorem txEmpty (env : ParseHost p lib H fs kind v heap)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4920#64, 4928))
    (taken : H.Owned heap (r 4 - 4824#64) 4832) (room : Room H heap (failRoom + 1))
    (u4 : u 4 = r 4 - 312#64) (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxBase + 2461#64, u, g, heap, fs⟩ Thrown := by
  have ⟨host, fail, _, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨_, value⟩ := known
  x_fail .readTx using code fail from taken, room
  exact thrown

set_option maxRecDepth 65536 in
/-- The bytes end before the lock time. -/
theorem txNoTime (env : ParseHost p lib H fs kind v heap)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4920#64, 4928))
    (taken : H.Owned heap (r 4 - 4824#64) 4832) (room : Room H heap (failRoom + 1))
    (u4 : u 4 = r 4 - 312#64) (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxBase + 2652#64, u, g, heap, fs⟩ Thrown := by
  have ⟨host, fail, _, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨_, value⟩ := known
  x_fail .readTx using code fail from taken, room
  exact thrown

end BtcLean.Impl.ISA.X86.Parse
