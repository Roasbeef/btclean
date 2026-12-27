import BtcLean.Impl.ISA.RV64.DoubleHashImage
import BtcLean.Impl.ISA.RV64.GoRuntimeCalls

/-!
  # The contracts of a P2SH spend can hold together on RV64

  Checked claims:
  * There are permissions, an arena and an image of the double hash for which
    one library meets all runtime contracts of the P2SH theorems.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages

/-- Permissions that execute the text of the binary and write only the arena
and the memory above it. So the code cannot change the records of the
runtime. -/
def access : Permissions where
  executable x := x.toNat < 0xa00000
  readable _ := True
  writable x := 0x10000100 ≤ x.toNat
  protectedCode _ low high := by omega

/-- An arena of 8 MiB above the data of the binary. The two cells have their
linked addresses. -/
def arena : GoBump writerAssert where
  first := btcdRV64WriterAssertBase
  last := btcdRV64TaprootWriterAssertBase
  slot := 0x10000000
  cache := 0x10000010
  table := 0x10000030
  low := 0x10000100
  size := 0x100000
  floor := 0x20000000
  cells := rfl
  aligned := by decide
  order := by decide
  stop := by decide

/-- The runtime can use the arena. -/
theorem usable : Usable access arena := by
  refine ⟨fun _ _ => trivial, fun _ low _ => ⟨trivial, low⟩, fun x mine => ?_⟩
  change ¬0x10000100 ≤ x.toNat
  have order := arena.order
  have cell : arena.table.toNat + 32 ≤ 0x10000100 := by decide
  unfold GoBump.Record at mine
  omega

private theorem texts : ∀ t ∈ Digest.codeParts,
    t.1.toNat % 2 = 0 ∧ t.1.toNat + t.2.size ≤ 0xa00000 := by
  decide +kernel

/-- One library, one view of the heap and one image meet all runtime contracts
of a P2SH spend, for all allowances of the other calls, when the check of a
signature allows no cache object. -/
theorem exists_services (pool : Word → BitVec 8) (V E : Service) (e fee e' k : Nat)
    (deep : 840 ≤ e ∧ 840 ≤ e')
    (none : ∀ I m sc, V.allows I m sc → sc = 0) :
    ∃ (own : Library) (p : Permissions) (A : GoBump writerAssert) (S : Service),
      ScriptHash.Services p (library own p A) A.strict S V E e fee e' 32 k ∧
        Concats p (library own p A) A.strict :=
  ⟨_, access, arena, Digest.linked arena.strict pool e' 32, services usable deep
    (hashing_performs usable)
    (Digest.linked_covers fun t mem => by
      obtain ⟨even, fits⟩ := texts t mem
      refine ⟨even, by omega, fun i hi => ?_⟩
      change (t.1 + BitVec.ofNat 64 i).toNat < 0xa00000
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega) le_rfl (SigCache.checks_nil none verifies)⟩

end BtcLean.Impl.ISA.RV64.Runtime
