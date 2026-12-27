import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheAt
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FindSite
import BtcLean.Impl.ISA.X86.Chain.Coins.OutPointHash
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
# A lookup in the hash table of a coin cache on x86-64

The memory of the table is the same as on RV64.

Checked claims:

* `FindSite.after`: the code, the cache and the outpoint survive changes of the stack.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheShape OutPointAt Since changes_copy
  changes_frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- What `_M_find_before_node` needs. The cache is at `v`, and RDX is the address of the
outpoint `o`. -/
structure FindSite (p : Permissions) (lib : Library) (H : Heap (UserData p)) (v : Word)
    (s : CacheShape) (o : OutPoint) (fs : Word) (r : Nat → Word) (m : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib fs
  /-- The code. -/
  code : Linked p CoreCoinsAMD64.image m
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 88#64, 88)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  taken : H.Owned m (r 4 - 88#64) 96
  /-- The cache. -/
  cache : CacheAt (user p) H v s m
  /-- The cache is not on the stack. -/
  off : ∀ f ∈ s.ranges v, Apart (r 4 - 88#64, 96) f
  /-- The outpoint. -/
  point : OutPointAt (user p) (r 2) o m
  /-- The outpoint is not on the stack. -/
  pointOff : Apart (r 4 - 88#64, 96) (r 2, 36)

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v fs : Word} {s : CacheShape}
  {o : OutPoint} {r : Nat → Word} {m heap : Memory}

/-- The code, the cache and the outpoint survive changes of the stack. -/
theorem FindSite.after (h : FindSite p lib H v s o fs r m)
    (changes : Changes [(r 4 - 88#64, 88)] m heap) :
    Linked p CoreCoinsAMD64.image heap ∧ CacheAt (user p) H v s heap ∧
      OutPointAt (user p) (r 2) o heap := by
  have stack := h.stack
  have top := h.top
  have part : Part (r 4 - 88#64, 88) (r 4 - 88#64, 96) := by region
  have step : Since H [] [(r 4 - 88#64, 88)] 0 m heap :=
    .changes changes (by simpa using RV64.Chain.taken_part h.taken part)
  exact ⟨h.code.frozen (changes_frozen (p := user p) changes (by simpa using by region)),
    h.cache.through (F := []) step.plain
      (by simpa using fun a n mem => (h.off (a, n) mem).mono part),
    h.point.copied (changes_copy changes (by simpa using h.pointOff.mono part))⟩

end BtcLean.Impl.ISA.X86.Chain
