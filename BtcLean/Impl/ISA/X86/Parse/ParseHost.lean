import BtcLean.Impl.ISA.BlockImages.CoreParseAMD64
import BtcLean.Impl.ISA.RV64.Parse.GuardIs
import BtcLean.Impl.ISA.X86.Chain.MallocCalls
import BtcLean.Impl.ISA.X86.Parse.FailHost
import BtcLean.Impl.ISA.X86.Parse.HashHost
import BtcLean.Impl.ISA.X86.Parse.Literal

/-!
  # What every reader of Core needs on x86-64

  Checked claims:
  * `user_low`: a user process writes to the lower half of the addresses.
  * `ParseHost.frozen`: the facts hold after every change of writable bytes.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Parse (GuardIs)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

/-- What every reader of Core needs besides its arguments: the guard of the
thread `fs` with the value `v`, the C library, the allocator, the functions for
failures with the category at `kind`, the code and its constants. -/
structure ParseHost (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v : Word)
    (m : Memory) : Prop where
  /-- The guard and the C library. -/
  host : Host p lib fs
  /-- The functions for failures. -/
  fail : FailHost p H lib kind m
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary (native H))
  /-- The code. -/
  code : Linked p CoreParseAMD64.image m
  /-- The value of the guard. -/
  known : GuardIs (user p) (fs + 40#64) v m
  /-- The last bytes of the outpoint of a new input. -/
  tail : Literal p coreAMD64OutPointTailBase 18446744069414584320#64 m
  /-- The counts of an object with one owner. -/
  counts : Literal p coreAMD64OwnerCountsBase 4294967297#64 m
  /-- The hasher. -/
  hash : HashHost p lib m

/-- A user process writes to the lower half of the addresses only. -/
theorem user_low {p : Permissions} {x : Word} (own : (user p).writable x) :
    x.toNat + 1 < 2 ^ 63 := by
  have low : x.toNat < 2 ^ 47 := own.1
  omega

/-- The facts survive changes of writable bytes. -/
theorem ParseHost.frozen {p : Permissions} {lib : Library} {H : Heap (UserData p)}
    {fs kind v : Word} {m heap : Memory} (h : ParseHost p lib H fs kind v m)
    (keep : Frozen (user p) m heap) : ParseHost p lib H fs kind v heap :=
  ⟨h.host, h.fail.frozen keep, h.heaps, h.code.frozen keep, h.known.frozen keep,
    h.tail.frozen keep, h.counts.frozen keep, h.hash.frozen keep⟩

end BtcLean.Impl.ISA.X86.Parse
