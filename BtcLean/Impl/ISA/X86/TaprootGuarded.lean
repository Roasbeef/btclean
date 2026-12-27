import BtcLean.Impl.ISA.GoHeapGuarded
import BtcLean.Impl.ISA.X86.ErrorCalls
import BtcLean.Impl.ISA.X86.SchnorrCalls
import BtcLean.Impl.ISA.X86.TagLookup

/-!
  # The calls of a Taproot spend and the guarded view of the heap on x86-64

  The guarded view of the heap has room only while the cache of the type
  assertion is valid. The contracts of the library do not depend on that.

  Checked claims:
  * The contracts of the lookup of a tag, of the BIP340 package and of the boxed
    error hold for the guarded view of the heap.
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

/-- The lookup of a tag works for the guarded view. -/
theorem Looks.guarded (h : Looks p lib H d) : Looks p lib G d :=
  fun I start key s e type image table zero size few source actual =>
    weaken (h I start key s (unguard e) type image table zero size few (guarded_source ▸ source)
      actual) fun _ ⟨back, span, found, effect⟩ => ⟨back, span, found, effect.guarded⟩

/-- So do the calls of the BIP340 package. -/
theorem SchnorrCalls.guarded (h : SchnorrCalls p lib H d most fee) :
    SchnorrCalls p lib G d most fee where
  key I start key s e arg few full room :=
    weaken (h.key I start key s (unguard e) (slice arg) few full (room.trans guarded_le))
      fun _ r => ⟨r.1, r.2.1, r.2.2.guarded⟩
  sig I start sig s e arg few room :=
    weaken (h.sig I start sig s (unguard e) (slice arg) few (room.trans guarded_le))
      fun _ r => ⟨r.1, r.2.1, r.2.2.guarded⟩
  verify I start key sig hash s e one two three k1 k2 k3 full room :=
    weaken (h.verify I start key sig hash s (unguard e) (slice one) (slice two) (slice three)
      k1 k2 k3 full (room.trans guarded_le)) fun _ r => ⟨r.1, r.2.1, r.2.2.guarded⟩

/-- So does the conversion of an error. -/
theorem ErrorCalls.guarded (h : ErrorCalls p lib H d) : ErrorCalls p lib G d :=
  fun I start s e type image read source room =>
    weaken (h I start s (unguard e) type image read (guarded_source ▸ source)
      (room.trans guarded_le)) fun _ r => ⟨r.1, r.2.guarded⟩

end BtcLean.Impl.ISA.X86
