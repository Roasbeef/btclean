import BtcLean.Impl.ISA.X86.EngineSetup
import BtcLean.Impl.ISA.X86.EngineHeaders
import BtcLean.Impl.ISA.RV64.EngineLive

/-!
  # Preserving the x86-64 Go engine during script allocation

  The engine is live when the constructor asks for a fresh script
  array. The second object must miss every byte of the first one.
  Above the outgoing argument slots, the only local store after the
  call saves the new array pointer.

  Checked claims:
  * The second response and the six array stores preserve the engine.
  * All original script arguments and the saved caller link survive.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (withObject)
open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {p : Permissions} {live : Word → Prop} {orig m heap : Memory} {r : Nat → Word}
  {sp vm pair script len cap : Word}

/-- Unchanged reads inside the engine retain its initialization. -/
theorem Initialized.after (init : Initialized m vm r)
    (keep : ∀ (off : Word) (n : Nat), off.toNat + n ≤ 440 →
      readLE heap (vm + off) n = readLE m (vm + off) n) :
    Initialized heap vm r := by
  obtain ⟨before, data⟩ := init
  exact ⟨before, fun off n fits => (keep off n fits).trans (data off n fits)⟩

/-- The second allocator retains all initialized fields of the first object. -/
theorem Initialized.afterCall (init : Initialized m vm r) (fresh : Allocated p live sp vm 440)
    (kept : Keeps (withObject live vm 440) m heap) : Initialized heap vm r := by
  apply init.after
  intro off n fits
  exact kept.read (by simpa using fresh.protectedSpan.field off.toNat n fits)

/-- Saving the script array and filling the six words retains all
initialized fields of the distinct engine. -/
theorem Initialized.afterHeaders (init : Initialized m vm r) (engine : Allocated p live sp vm 440)
    (array : Allocated p (withObject live vm 440) sp pair 48) (script len cap : Word) :
    Initialized (writeHeaders m sp pair script len cap r) vm r := by
  apply init.after
  intro off n fits
  apply read_writeHeaders
  · simpa using (engine.2.2.2.flip.storeField 176 8 (by decide)).field off.toNat n fits
  · simpa using (array.apart engine.protectedSpan).field off.toNat n fits

/-- The original live data outside the stack survives both allocations
and all the writes into the array. -/
theorem preserved_headers (prior : Preserved live sp 296 m heap)
    (array : Allocated p (withObject live vm 440) sp pair 48) (script len cap : Word)
    (r : Nat → Word) :
    Preserved live sp 296 m (writeHeaders heap sp pair script len cap r) := by
  intro a n alive sep
  exact (read_writeHeaders (sep.storeField 176 8 (by decide))
    (array.apart (alive.mono (fun _ h => .inl h)))).trans (prior _ _ alive sep)

/-- After writing the headers all spilled arguments and the original
return link are still available. -/
theorem Spills.afterHeaders (saved : Spills orig m sp r script len cap)
    (stack : DisjointRead pair 48 sp 296) :
    Spills orig (writeHeaders m sp pair script len cap r) sp r script len cap := by
  have keep (off : Word) (n : Nat) (fits : off.toNat + n ≤ 296)
      (miss : DisjointRead (sp + 176) 8 (sp + off) n) :
      readLE (writeHeaders m sp pair script len cap r) (sp + off) n = readLE m (sp + off) n :=
    read_writeHeaders miss (by simpa using stack.field off.toNat n fits)
  constructor <;> simp (disch := first | decide | apply DisjointRead.atOffsets; decide) only [keep]
  exacts [saved.length, saved.capacity, saved.ptr, saved.bp, saved.link, saved.itab,
    saved.fetcher, saved.pk, saved.pkLength, saved.pkCap, saved.tx, saved.index, saved.flags,
    saved.sigCache, saved.hashCache, saved.amount]

/-- The local engine pointer survives the array-pointer store and
the six stores in the new array. -/
theorem engine_slot (saved : readLE m (sp + 184) 8 = vm)
    (stack : DisjointRead pair 48 sp 296) (script len cap : Word) (r : Nat → Word) :
    readLE (writeHeaders m sp pair script len cap r) (sp + 184) 8 = vm :=
  (read_writeHeaders (DisjointRead.atOffsets _ (by decide))
    (stack.field 184 8 (by decide))).trans saved

end BtcLean.Impl.ISA.X86.NewEngine
