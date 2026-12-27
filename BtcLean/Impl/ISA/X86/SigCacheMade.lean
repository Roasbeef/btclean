import BtcLean.Impl.ISA.X86.GoCompares
import BtcLean.Impl.ISA.X86.LoopImageSteady
import BtcLean.Impl.ISA.X86.SigCacheLinked
import BtcLean.Impl.ISA.X86.SigCacheObject
import BtcLean.Impl.ISA.X86.SigCachePlace
import BtcLean.Impl.ISA.X86.SigCacheTools

/-!
  # A signature cache from NewSigCache on x86-64

  btcd makes its signature cache with NewSigCache and gives it to every engine.
  This module says what such a cache is for an engine: its methods are linked,
  the object has the address of a Go map, and the runtime serves the lock, the
  map and the comparison of bytes.

  Checked claims:
  * The conditions stay true while the inputs do, also with more inputs.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages

/-- The object at `sc` is a signature cache with its map at `M`. The runtime
functions behind it need `d` bytes of stack, and each takes at most `fee` from
the heap. -/
structure Made (p : Permissions) (lib : Library) (H : GoHeap) (d fee : Nat) (I : Word → Prop)
    (start : Memory) (sc M : Word) : Prop where
  /-- The runtime serves the lock and the map. -/
  tools : CacheTools p lib H d fee sc M
  /-- The fields of the cache. -/
  object : CacheObject p H I start sc M
  /-- The code of the method checkSignature. -/
  check : Linked p I start (btcdAMD64SigCacheCheckBase, btcdAMD64SigCacheCheck)
  /-- The code that Exists runs or calls. -/
  existsCode : ∀ t ∈ existsCodes, Linked p I start t
  /-- The code that Add runs or calls. -/
  addCode : ∀ t ∈ addCodes, Linked p I start t
  /-- The runtime compares bytes. -/
  compares : Compares p lib H
  /-- The permitted addresses are user addresses. -/
  user : Canonical p
  /-- The flag of the garbage collector can be read. It may have any value. -/
  barrier : Span p.readable Add.collecting 4

variable {p : Permissions} {lib : Library} {H : GoHeap} {d fee : Nat} {I J : Word → Prop}
  {start heap : Memory} {sc M : Word}

/-- The conditions stay true while the inputs do, also with more inputs. -/
theorem Made.now (h : Made p lib H d fee I start sc M) (sub : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = start x) : Made p lib H d fee J heap sc M := by
  have keep : ∀ x, I x → J x ∧ heap x = start x := fun x one => ⟨sub x one, same x one⟩
  exact ⟨h.tools, h.object.now sub same, h.check.steady keep,
    fun t one => (h.existsCode t one).steady keep, fun t one => (h.addCode t one).steady keep,
    h.compares, h.user, h.barrier⟩

end BtcLean.Impl.ISA.X86.SigCache
