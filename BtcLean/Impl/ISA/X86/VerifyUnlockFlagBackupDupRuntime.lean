import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupDupAlloc

/-!
  # Growing the active stack around the P2SH backup

  OP_DUP reuses a reader slot, doubles the array for the two
  inherited payloads, and obtains the next indexed payload.
  Every service call uses the original concrete pool.

  Checked claims:
  * The new four-slot array and key allocation avoid the entire saved region.
  * Both copy variants and both releases have concrete replies.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open StackItems (Items withItems withRegion)
open Core.SequencePool (Earlier reader)
open VerifyWitness (low)
open VerifyPairExample (resumed)
open Eval.Payload (withBuffer)
open Eval.Payload.Sequence (inserting)

variable {flags : Script.Flags} {signature key tail : List UInt8}
  {address stack : Word} {items : Items}

/-- Growth after two active items protects the saved stack,
including during both array and payload allocations. -/
theorem growth (ready : Supply s.mem 2) (prior : Earlier live items)
    (depth : items.length = 2) (bound : n ≤ 520) :
    Eval.Dup.Grow permissions (withItems reserved items) respond 0 move sp low 0x6000
      stack (Core.SequencePool.headers 2) address n s 2 := by
  intro ptr t path _ _
  obtain ⟨rfl, state⟩ := Dup.prepared ready bound path
  have more : Extended (inserting live (reader n) n items)
      (withBuffer (withItems reserved items) (reader n) n) := by
    rw [show inserting live (reader n) n items =
      withBuffer (withItems live items) (reader n) n from StackItems.withItems_region]
    exact (extendedItems items).region _ _
  have old := more.region (Core.SequencePool.headers 2) 48
  have both := old.region (Core.SequencePool.headers 4) 96
  have space := ((prior.reserve bound).array (count := 2) (by decide)).array
    (count := 4) (by decide)
  rw [depth] at space
  refine ⟨⟨?_, ?_, ?_⟩, arrayRelease _ _⟩
  · intro request _ pc _ _ top _ ret arg
    exact ⟨_, headerAt (count := 4) pc top ret arg (by decide), resumed _ _ _,
      old.alloc (a := Core.SequencePool.headers 4) (prior.arrayFresh access (by omega) bound
        (d := 2) (count := 4) (by decide) (by decide)) (by decide)⟩
  · intro fresh mid alloc _
    obtain ⟨rfl, next⟩ := state.headers (count := 4) (by decide) alloc
    intro request trace pc _ _ top _ ret _
    exact ⟨_, payloadAt pc top ret (.inl rfl) (next.path trace).1, both.counter space request,
      both.alloc (space.payloadFresh access (by decide) bound) (by
        change 0x4000800 + n ≤ 0x4580000
        omega)⟩
  intro _
  refine ⟨state.2, ?_, separate (by decide) (by decide +kernel) (by decide +kernel),
    ?_, separate (by decide) (by decide) (by decide), fun _ _ => library _⟩
  · exact (held (by decide +kernel)).mono fun _ h => .inl (.inl (.inl (.inl h)))
  exact (held (by decide)).mono fun _ h => .inl (.inl (.inl (.inl h)))

/-- The checked dispatch and original key length suffice for
all the runtime calls made by the two-item OP_DUP handler. -/
theorem Dispatched.runtime (run : Dispatched flags signature key tail ptr address s t)
    (prior : Earlier live [(ptr, signature), (address, key)]) (bound : key.length ≤ 520) :
    Eval.Dup.HandlerRuntime permissions (withItems reserved [(ptr, signature), (address, key)])
      respond 0 move sp low 0x6000 (sp + 1984#64) (Core.SequencePool.headers 2)
      address key.length t 2 := by
  refine ⟨temporary prior rfl run.main.storage.2.1.tail.head.1 bound, ?_,
    growth run.supply prior rfl bound, ?_⟩
  · intro _
    exact ⟨run.supply.2, StackItems.prior _ (reserved.low (held (by decide +kernel))),
      StackItems.prior _ (reserved.low (held (by decide))),
      separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide), library _⟩
  rintro _ _ _ _ _ _ _ _ call ⟨_, pc, _⟩
  exact ⟨_, deleteAt pc, resumed _ _ _⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
