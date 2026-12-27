import BtcLean.Impl.ISA.GoShared
import BtcLean.Impl.ISA.HashSlice
import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # The object of btcd's signature cache on x86-64

  The object starts with a lock of 24 bytes. The counter of its readers is at
  the offset 16, and all goroutines change it. The address of the map and the
  largest number of entries follow at the offsets 24 and 32. They never
  change after NewSigCache, so they are inputs of a run.

  Checked claims:
  * During a run the two fields have the values from its start.
  * Memory that keeps the inputs keeps the fields.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

/-- The cache at `sc` has the map at `M`. -/
structure CacheObject (p : Permissions) (H : GoHeap) (I : Word → Prop) (start : Memory)
    (sc M : Word) : Prop where
  /-- The lock can be read. -/
  lock : Span p.readable sc 24
  /-- The counter of the readers can be written. -/
  counter : Span p.writable (sc + 16) 4
  /-- No routine relies on that counter. -/
  shared : Shared p writerAssert H (sc + 16) 4
  /-- The other two fields are inputs. -/
  fields : Span (fun x => p.readable x ∧ I x) (sc + 24) 16
  /-- The address of the map. -/
  map : readLE start (sc + 24) 8 = M
  /-- NewSigCache makes the map, so the address is not nil. -/
  made : M ≠ 0
  /-- The first word of the map is the number of its entries. -/
  count : Span p.readable M 8

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {start m : Memory} {sc M g : Word}
  {a : StackArea}

/-- The counter of the readers can be read. -/
theorem CacheObject.tally (h : CacheObject p H I start sc M) : Span p.readable (sc + 16) 4 :=
  h.lock.field 16 4 (by decide)

/-- A field after the lock can be read. -/
theorem CacheObject.may (h : CacheObject p H I start sc M) (off : Nat) (fits : off + 8 ≤ 16) :
    Span p.readable (sc + BitVec.ofNat 64 (24 + off)) 8 := by
  have span := (h.fields.field off 8 fits).mono fun _ h => h.1
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc]

/-- The address of the map during a run. -/
theorem CacheObject.mapNow (h : CacheObject p H I start sc M) (f : GoFrame p H a g I start m) :
    readLE m (sc + 24) 8 = M := by
  have span := (h.fields.field 0 8 (by decide)).mono fun _ h => h.2
  rw [show sc + 24 + BitVec.ofNat 64 0 = sc + 24 from BitVec.add_zero _] at span
  exact (f.read span).trans h.map

/-- The largest number of entries during a run is the one at its start. -/
theorem CacheObject.mostNow (h : CacheObject p H I start sc M) (f : GoFrame p H a g I start m) :
    readLE m (sc + 32) 8 = readLE start (sc + 32) 8 := by
  have span := (h.fields.field 8 8 (by decide)).mono fun _ h => h.2
  rw [show sc + 24 + BitVec.ofNat 64 8 = sc + 32 from BitVec.add_assoc _ _ _] at span
  exact f.read span

/-- Memory that keeps the inputs keeps the fields, also with more inputs. -/
theorem CacheObject.now {J : Word → Prop} (h : CacheObject p H I start sc M)
    (sub : ∀ x, I x → J x) (same : ∀ x, I x → m x = start x) : CacheObject p H J m sc M where
  __ := h
  fields := h.fields.mono fun x one => ⟨one.1, sub x one.2⟩
  map := by
    have span := (h.fields.field 0 8 (by decide)).mono fun _ h => h.2
    rw [show sc + 24 + BitVec.ofNat 64 0 = sc + 24 from BitVec.add_zero _] at span
    exact (Taproot.read_kept same span).trans h.map

end BtcLean.Impl.ISA.X86.SigCache
