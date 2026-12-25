import BtcLean.Impl.ISA.GoHeapGuarded
import BtcLean.Impl.ISA.X86.TreeCalls

/-!
  # The calls of a script path and the guarded view of the heap on x86-64

  The guarded view of the heap has room only while the cache of the type
  assertion is valid. The contracts of the library do not depend on that.

  Checked claims:
  * The contracts for the commitment of a script path hold for the guarded view
    of the heap.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.GoHeap
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {start m : Memory}
  {s : State} {d fee most slots : Nat} {base ptr cap len : Word} {a : StackArea}
  {code : Array (BitVec 8)} {result post : State → Prop} {bytes : List UInt8}

/-- The guarded view of the heap. -/
local notation "G" => GoHeap.guarded H writerAssert p

private theorem weaken (h : Answers lib s result) (next : ∀ t, result t → post t) :
    Answers lib s post := ⟨h.1, h.2.1, fun t reply => next t (h.2.2 t reply)⟩

private theorem unguard (e : GoEnter p G d slots base code I start s) :
    GoEnter p H d slots base code I start s := ⟨e.run, e.loaded, e.canonical, e.frame.unguard⟩

private theorem slice (h : SliceArg p G a m ptr len cap bytes) :
    SliceArg p H a m ptr len cap bytes := ⟨h.size, h.room, guarded_source ▸ h.source, h.bytes⟩

/-- The library serves the calls of the commitment check for the guarded view. -/
theorem TreeCalls.guarded (h : TreeCalls p lib H d most fee) :
    TreeCalls p lib G d most fee where
  tagged k I start input s e tag len cap image one one' even list size fits source actual few
      room :=
    weaken (h.tagged k I start input s (unguard e) tag len cap image one one' even
      (guarded_source ▸ list) size fits (guarded_source ▸ source) actual few
      (room.trans guarded_le)) fun _ ⟨r1, r2, r3, r4, r5, r6, r7⟩ =>
        ⟨r1, r2, r3, r4, r5, r6, r7.guarded⟩
  make I start n s e type image zero cap few room :=
    weaken (h.make I start n s (unguard e) type image zero cap few (room.trans guarded_le))
      fun _ ⟨r1, r2, r3, r4, r5, r6⟩ => ⟨r1, r2, r3, r4, r5, r6.guarded⟩
  compare I start a b s e one two few few' :=
    weaken (h.compare I start a b s (unguard e) (slice one) (slice two) few few')
      fun _ r => ⟨r.1, r.2.1, r.2.2.guarded⟩
  tweak I start key hash s e arg actual few full room :=
    weaken (h.tweak I start key hash s (unguard e) (slice arg) actual few full
      (room.trans guarded_le)) fun _ r => ⟨r.1, r.2.1, r.2.2.guarded⟩
  errors I start s e image same :=
    weaken (h.errors I start s (unguard e) image same) fun _ r => ⟨r.1, r.2.1, r.2.2.guarded⟩

end BtcLean.Impl.ISA.X86
