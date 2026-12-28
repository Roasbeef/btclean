import BtcLean.Impl.ISA.Spend.TxOverlay

/-!
  # A signature cache in the example memory on x86-64

  btcd's caller may give NewEngine a signature cache from NewSigCache. Goroutines share the lock
  of the cache, its map and the place for a new entry, so no routine may rely on their bytes. They
  lie in a gap of 4096 bytes behind the arena of the example, which the allocator never hands out.
  The lock ends where the gap ends. The address of the map and the most entries follow it. They
  never change, and the caller relies on them.

  Checked claims:
  * The two fields change no byte outside their 16 bytes.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

variable {x : Word} {m : Memory}

/-- The start of the gap behind the arena. -/
def hollow : Word := 0x790000000000

/-- The address of the cache object. Its lock has 24 bytes and ends with the gap. -/
def keeper : Word := 0x790000000fe8

/-- The address of its map. The map has no entries. -/
def entries : Word := 0x790000000800

/-- The most entries of the cache. -/
def keeperLimit : Word := 100000

/-- The two fields of the cache that NewSigCache fills in. -/
def keeperParts : List Segment := [.field (keeper + 24) entries, .field (keeper + 32) keeperLimit]

/-- The fields follow each other. -/
theorem keeper_ordered : Segment.ordered 0x790000001000 keeperParts = true := by decide

/-- The fields change no byte outside their 16 bytes. -/
theorem keeper_outside (away : x.toNat < 0x790000001000 ∨ 0x790000001010 ≤ x.toNat) :
    Segment.loadWith m keeperParts x = m x := by
  refine Segment.outsideWith fun part mem => ?_
  have := x.isLt
  simp only [keeperParts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · change 8 ≤ (x - (keeper + 24)).toNat
    rw [BitVec.toNat_sub, show (keeper + 24).toNat = 0x790000001000 from rfl]
    omega
  · change 8 ≤ (x - (keeper + 32)).toNat
    rw [BitVec.toNat_sub, show (keeper + 32).toNat = 0x790000001008 from rfl]
    omega

end BtcLean.Impl.ISA.X86.Model
