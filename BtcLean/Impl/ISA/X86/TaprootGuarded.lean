import BtcLean.Impl.ISA.GoHeapGuarded
import BtcLean.Impl.ISA.X86.AnnexCalls
import BtcLean.Impl.ISA.X86.BufferScripts
import BtcLean.Impl.ISA.X86.ErrorCalls
import BtcLean.Impl.ISA.X86.SchnorrCalls
import BtcLean.Impl.ISA.X86.TagLookup
import BtcLean.Impl.ISA.X86.TagRuns
import BtcLean.Impl.ISA.X86.WriteRuns

/-!
  # The calls of a Taproot spend and the guarded view of the heap on x86-64

  The guarded view of the heap has room only while the cache of the type
  assertion is valid. The contracts of the library do not depend on that.

  Checked claims:
  * The contracts of the buffer, of the annex closure, of the BIP340 package and
    of the boxed error hold for the guarded view of the heap.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.GoHeap
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {start first m : Memory}
  {s : State} {d fee most slots : Nat} {base o ptr cap len : Word} {a : StackArea}
  {code : Array (BitVec 8)} {result post : State → Prop} {msg bytes : List UInt8}

/-- The guarded view of the heap. -/
local notation "G" => GoHeap.guarded H writerAssert p

private theorem weaken (h : Answers lib s result) (next : ∀ t, result t → post t) :
    Answers lib s post := ⟨h.1, h.2.1, fun t reply => next t (h.2.2 t reply)⟩

private theorem unguard (e : GoEnter p G d slots base code I start s) :
    GoEnter p H d slots base code I start s := ⟨e.run, e.loaded, e.canonical, e.frame.unguard⟩

private theorem buffer (b : GoBuffer p G a I first o ptr cap msg m) :
    GoBuffer p H a I first o ptr cap msg m :=
  ⟨b.head.unguard, b.data.unguard, b.aligned, b.apart, b.newHead, b.newData, b.holds⟩

private theorem slice (h : SliceArg p G a m ptr len cap bytes) :
    SliceArg p H a m ptr len cap bytes := ⟨h.size, h.room, guarded_source ▸ h.source, h.bytes⟩

private theorem held (b : HeldBuffer p G a I o ptr cap msg m) :
    HeldBuffer p H a I o ptr cap msg m :=
  ⟨b.head.unguard, b.data.unguard, b.aligned, b.apart, b.nil, b.holds⟩

/-- The facts about the methods of the buffer hold for the guarded view. -/
theorem WriteRuns.guarded (h : WriteRuns p lib H d most fee I m) :
    WriteRuns p lib G d most fee I m where
  byte J start ptr cap msg s sub same e own few room :=
    (h.byte J start ptr cap msg s sub same (unguard e) (held own) few
      (room.trans guarded_le)).mono fun _ r => ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.guarded⟩
  write J start ptr cap msg input s sub same e own few room size fits source clear actual :=
    (h.write J start ptr cap msg input s sub same (unguard e) (held own) few
      (room.trans guarded_le) size fits (guarded_source ▸ source) clear actual).mono
      fun _ r => ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.guarded⟩

/-- The facts about TaggedHash hold for the guarded view. -/
theorem TagRuns.guarded (h : TagRuns p lib H d most fee I m) : TagRuns p lib G d most fee I m :=
  fun J start tag input s sub same e args few room =>
    (h J start tag input s sub same (unguard e)
      (by simpa only [TagHash.Args, TagHash.Message, guarded_source] using args) few
      (room.trans guarded_le)).mono fun _ ⟨back, new, out, effect⟩ =>
        ⟨back, ⟨new.read, new.write, new.free, new.live⟩, out, effect.guarded⟩

/-- The lookup of a tag works for the guarded view. -/
theorem Looks.guarded (h : Looks p lib H d) : Looks p lib G d :=
  fun I start key s e type image table zero size few source actual =>
    weaken (h I start key s (unguard e) type image table zero size few (guarded_source ▸ source)
      actual) fun _ ⟨back, span, found, effect⟩ => ⟨back, span, found, effect.guarded⟩

/-- The library serves the four writers for the guarded view. -/
theorem BufferScripts.guarded (h : BufferScripts p lib H d most fee) :
    BufferScripts p lib G d most fee where
  script I start first ptr cap msg input s e tab image own few pver size fits source clear actual
      room :=
    weaken (h.script I start first ptr cap msg input s (unguard e) tab image (buffer own) few pver
      size fits (guarded_source ▸ source) clear actual (room.trans guarded_le))
      fun _ r => ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.guarded⟩
  output I start first ptr cap msg s e tab image own pver version few room even source clear script
      apart :=
    weaken (h.output I start first ptr cap msg s (unguard e) tab image (buffer own) pver version
      few (room.trans guarded_le) even (guarded_source ▸ source) clear (guarded_source ▸ script)
      apart) fun _ r => ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.guarded⟩
  number I start first ptr cap msg s e tab image own order bytes zero type few room even source
      clear :=
    weaken (h.number I start first ptr cap msg s (unguard e) tab image (buffer own) order bytes zero
      type few (room.trans guarded_le) even (guarded_source ▸ source) clear)
      fun _ r => ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.guarded⟩
  outpoint I start first ptr cap msg s e tab image own pver version few room even source clear :=
    weaken (h.outpoint I start first ptr cap msg s (unguard e) tab image (buffer own) pver version
      few (room.trans guarded_le) even (guarded_source ▸ source) clear)
      fun _ r => ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.guarded⟩

/-- So does the call of the annex closure. -/
theorem AnnexCalls.guarded (h : AnnexCalls p lib H d most fee) :
    AnnexCalls p lib G d most fee where
  hash I start input s e few size fits source actual room :=
    weaken (h.hash I start input s (unguard e) few size fits (guarded_source ▸ source) actual
      (room.trans guarded_le)) fun _ ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ =>
        ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10.guarded⟩

/-- So does the BIP340 package. -/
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
