import BtcLean.Impl.ISA.RV64.SigCacheLinked
import BtcLean.Impl.ISA.RV64.SigCacheObject
import BtcLean.Impl.ISA.RV64.SigCacheTools
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # A signature cache from NewSigCache on RV64

  btcd makes its signature cache with NewSigCache and gives it to every engine.
  This module says what such a cache is for an engine: its methods are linked,
  the object has the address of a Go map, and the runtime serves the lock and
  the map.

  Checked claims:
  * The conditions stay true while the inputs do, also with more inputs.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages (btcdRV64Barrier)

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
  check : Linked p I start (btcdRV64SigCacheCheckBase, btcdRV64SigCacheCheck)
  /-- The code that Exists runs or calls. -/
  existsCode : ∀ t ∈ existsCodes, Linked p I start t
  /-- The code that Add runs or calls. -/
  addCode : ∀ t ∈ addCodes, Linked p I start t
  /-- The comparison of bytes does not use vector instructions. -/
  vector : p.readable vectorFlag ∧ I vectorFlag ∧ start vectorFlag = 0
  /-- The flag of the garbage collector can be read. It may have any value. -/
  barrier : DataAccess p.readable btcdRV64Barrier 4

variable {p : Permissions} {lib : Library} {H : GoHeap} {d fee : Nat} {I J : Word → Prop}
  {start heap : Memory} {sc M : Word}

/-- The conditions stay true while the inputs do, also with more inputs. -/
theorem Made.now (h : Made p lib H d fee I start sc M) (sub : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = start x) : Made p lib H d fee J heap sc M := by
  have more {t : Word × Array (BitVec 8)} (code : Linked p I start t) : Linked p J heap t :=
    ⟨code.1, code.2.1.mono sub, fun i hi => (same _ (code.2.1.2 i hi)).trans (code.2.2 i hi)⟩
  exact ⟨h.tools, h.object.now sub same, more h.check, fun t one => more (h.existsCode t one),
    fun t one => more (h.addCode t one),
    ⟨h.vector.1, sub _ h.vector.2.1, (same _ h.vector.2.1).trans h.vector.2.2⟩, h.barrier⟩

end BtcLean.Impl.ISA.RV64.SigCache
