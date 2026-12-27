import BtcLean.Impl.ISA.BlockImages.CoreParseRV64
import BtcLean.Impl.ISA.RV64.Parse.HashHost
import BtcLean.Impl.ISA.RV64.Parse.Mosts
import BtcLean.Impl.ISA.RV64.Parse.Parsed

/-!
  # The code, the library and the constants of the readers of Core on RV64

  Checked claims:
  * `ParseHost.frozen`: the facts survive changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Chain Wide

/-- What every reader of Core needs besides its arguments: the guard at `cell`
with the value `v`, the C library, the allocator, the functions for failures
with the category at `kind`, the code and its constants. -/
structure ParseHost (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (m : Memory) : Prop where
  /-- The guard and the C library. -/
  host : Host p lib cell m
  /-- The functions for failures. -/
  fail : FailHost p H lib kind m
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary H)
  /-- The code. -/
  code : Linked p CoreParseRV64.image m
  /-- The value of the guard. -/
  known : GuardIs p cell v m
  /-- Constants for the numbers of records. -/
  rows : Inverses p m
  /-- The largest numbers of records. -/
  most : Mosts p m
  /-- A user process writes to the lower half of the addresses, but not to its
  last byte. -/
  low : ∀ x, p.writable x → x.toNat + 1 < 2 ^ 63
  /-- The hasher. -/
  hash : HashHost p lib m

/-- The facts survive changes of writable bytes. -/
theorem ParseHost.frozen {p : Permissions} {lib : Library} {H : Heap (Data p)}
    {cell kind v : Word} {m heap : Memory} (h : ParseHost p lib H cell kind v m)
    (keep : Frozen p m heap) : ParseHost p lib H cell kind v heap :=
  ⟨h.host.frozen keep, h.fail.frozen keep, h.heaps, h.code.frozen keep, h.known.frozen keep,
    h.rows.frozen keep, h.most.frozen keep, h.low,
    h.hash.frozen keep⟩

end BtcLean.Impl.ISA.RV64.Parse
