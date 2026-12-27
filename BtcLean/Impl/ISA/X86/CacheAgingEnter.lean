import BtcLean.Impl.ISA.Core.CacheIndex
import BtcLean.Impl.ISA.X86.CacheAgingAt
import BtcLean.Impl.ISA.X86.StackHold

/-!
  # The entry to the code that ages Core's signature cache on x86-64

  CuckooCache::cache::epoch_check counts the new entries. When the counter is
  zero, it looks at the ages of all entries.

  Checked claims:
  * The prologue stores the guard in a fixed slot.
  * The code goes on with the next value of the counter or with the first loop.
-/

namespace BtcLean.Impl.ISA.X86.CacheAging

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp fs guard back : Word}
  {m : Memory} {r : Nat → Word} {f : Flags}

/-- The code is at the head of the first loop with entry `i`. -/
structure Counting (p : Permissions) (sp fs : Word) (T : CacheTable) (I : CacheImports)
    (guard back : Word) (base : Memory) (r : Nat → Word) (off : Word) (i : Nat) (t : State) :
    Prop extends At p sp fs T I guard back base r off t where
  /-- The index of the entry. -/
  index : t.regs 1 = word i
  /-- The ages. -/
  ages : t.regs 8 = T.epochs
  /-- The number of entries. -/
  count : t.regs 9 = word T.size
  /-- The counter is zero. -/
  zero : t.regs 6 = 0

/-- The prologue. The code goes on in one of two places, which depends on the
counter. -/
theorem enter (w : World p frame.zone sp fs T I guard m) (top : r 4 = sp + 24#64)
    (place : r 7 = T.place + 208#64) (link : readLE m (sp + 24#64) 8 = back)
    (df : (r dfSlot).getLsbD 0 = false) :
    CheckedArrives p ⟨here, r, f, m, fs⟩ (fun t =>
      At p sp fs T I guard back m r 264#64 t ∨
      At p sp fs T I guard back m r 38#64 t ∧ t.regs 6 = 0) := by
  obtain ⟨code, ex⟩ := w.linked .epochCheck
  replace code : Mapped here coreAMD64CuckooEpochCheck m := code
  replace ex : UserSpan p.executable here coreAMD64CuckooEpochCheck.size := ex
  have room : StackRoom p 0 24 8 sp := w.room
  have tls : UserSpan p.readable (fs + 40#64) 8 := w.guardCell.area.1
  have value := w.guardCell.at_
  have load := (w.object 288#64 4 (by decide)).1
  obtain ⟨c, counter⟩ :
      ∃ c, ((readLE m (T.place + 288#64) 4).truncate 32).zeroExtend 64 = c := ⟨_, rfl⟩
  have shape : (c.truncate 32).zeroExtend 64 = c := by rw [← counter]; bv_decide
  x86_loads code room [top, place, value, counter]
  refine store_next code ex (by stack_access room) fun code => ?_
  x86_loads code room [shape]
  have start {off : Word} {s : Nat → Word} {f : Flags} (site : CallSite sp fs r (here + off)
      ⟨here + off, s, f, storeLE 8 m (sp + 8#64) guard, fs⟩) (object : s 7 = T.place + 208#64) :
      At p sp fs T I guard back m r off
        ⟨here + off, s, f, storeLE 8 m (sp + 8#64) guard, fs⟩ := by
    refine ⟨Body.start (F := frame) (os := [(8#64, 8)]) w site storeLE_changes (by decide) ?_,
      object⟩
    simp only [Slots, Frame.values, List.map_nil, List.forall_mem_cons]
    refine ⟨?_, ?_, by simp⟩ <;> x86_norm [link]
  by_cases zero : c = 0
  · subst zero
    simp (config := { decide := true }) only [↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, .inr ⟨start ⟨rfl, rfl, by
      simp [calleeSaved, put_apply], rfl, df⟩ place, rfl⟩⟩
  · rw [ite_eq_left (by simpa using zero)]
    exact ⟨by dsimp only; decide, _, .refl, .inl (start ⟨rfl, rfl, by
      simp [calleeSaved, put_apply], rfl, df⟩ place)⟩

/-- The first loop starts. -/
theorem countStart {base : Memory} {t : State} (h : At p sp fs T I guard back base r 38#64 t)
    (zero : t.regs 6 = 0) :
    CheckedArrives p t (Counting p sp fs T I guard back base r 88#64 0) := by
  obtain ⟨h, object⟩ := h
  obtain ⟨code, ex⟩ := h.text .epochCheck rfl rfl
  have room : StackRoom p 0 24 8 sp := h.world.room
  have pos := h.world.layout.pos
  have small := h.world.layout.small
  have fields := h.world.fields
  have number := fields.sizeAt
  have ages := fields.epochsAt
  have load := (h.world.object 232#64 4 (by decide)).1
  have load2 := (h.world.object 248#64 8 (by decide)).1
  have keepH := h
  cache_open h t as q f mem top kept df
  dsimp only at object number ages zero
  have flat := Core.CacheIndex.flat small
  have some := Core.CacheIndex.positive small pos
  x86_loads code room [object, number, ages, flat]
  rw [ite_eq_right fun eq => some (beq_iff_eq.mp eq)]
  x86_loads code room [object, number, ages, flat]
  exact ⟨by dsimp only; decide, _, .refl, ⟨{ keepH with
    site := ⟨rfl, top, by cache_kept kept with [], rfl, df⟩ }, object⟩, rfl, rfl, rfl, zero⟩

end BtcLean.Impl.ISA.X86.CacheAging
