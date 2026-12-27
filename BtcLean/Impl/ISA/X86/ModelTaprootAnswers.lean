import BtcLean.Impl.ISA.X86.EngineLookedUp
import BtcLean.Impl.ISA.X86.ModelObjects
import BtcLean.Impl.ISA.X86.ModelPush
import BtcLean.Impl.ISA.X86.ModelTaprootMemory

/-!
  # The runtime answers the lookup of the spent output in the example on x86-64

  For a witness program NewEngine asks the runtime for a table with one pointer
  for each input, and it asks the fetcher for the spent output. The table is the
  next free part of the arena, behind the four objects of NewEngine and, for a
  program inside P2SH, behind a push. The fetcher returns the record of the
  output.

  Checked claims:
  - the runtime and the fetcher meet both contracts;
  - the address of the table and the counter of the arena after the lookup.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64.NewEngine (withObject roots)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.FetchPrevOut
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.Services (next ret width fetchAt)

variable {s t u start stop : State} {m : Memory} {k : Nat} {x g fs n q : Word}
  {protect : Word → Prop} {r : Nat → Word} {f : Flags}
  {vm pair main alt row obj out : Word} {alive : Word → Prop} {w : State}

/-- The frame of the lookup lies between the arena and the frame of NewEngine. -/
private theorem lookup_nat : (lookup old).toNat = 0x7cffffffff88 := by decide

private theorem table_reply (call : TableCall permissions (lookup old) g fs n s) :
    next arena s = ret s (arena.top s.mem) (word (8 * n.toNat)) (word (8 * n.toNat))
      (arena.take s.mem (8 * n.toNat) fun _ => 0) := by
  unfold next
  dsimp only
  rw [call.pc]
  iterate 2 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl, call.type, call.size.2,
    show width btcdAMD64TxOutPointerTypeBase = 8 by decide]

/-- The answer to the request for a table. -/
private theorem table_answered (used : arena.used s.mem = k) (few : k + n.toNat ≤ 0xf1fff800000)
    (busy : ∀ x, protect x → Busy k x) (call : TableCall permissions (lookup old) g fs n s) :
    (next arena s).regs 0 = spot k ∧ arena.used (next arena s).mem = k + n.toNat ∧
      Next.Resumes protect s (next arena s) ∧
      Allocated permissions protect (lookup old) ((next arena s).regs 0) (8 * n.toNat) := by
  obtain ⟨top, after, keeps, storage, write, -⟩ := fresh (n := 8 * n.toNat) used (by omega) busy
    fun _ => 0
  rw [table_reply call]
  refine ⟨?_, after.trans (by omega), ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, keeps⟩, storage, write,
    ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [spot_nat (by omega)]
    exact top
  · change (arena.top s.mem).toNat % 8 = 0
    omega
  change DisjointRead (arena.top s.mem) (8 * n.toNat) (lookup old) 296
  have place := lookup_nat
  exact apart (by omega) (by omega) (.inl (by omega))

/-- After the table the caches are valid. -/
private theorem table_cached
    (via : ViaTable permissions protect respond (lookup old) g fs n q start stop)
    (few : arena.used start.mem + n.toNat ≤ 0xf1fff800000) :
    writerAssert.Cached permissions arena.heap stop.mem := by
  obtain ⟨s, t, run, call, reply, -, -, -, rest⟩ := via
  obtain rfl := Option.some.inj reply
  refine cached_frozen rest ?_
  rw [table_reply call]
  refine arena.take_cached usable.1 ?_ _
  have := frozen_used run
  change 8 * ((8 * n.toNat + 7) / 8) ≤ 8 * (0xf1fff800000 - arena.used s.mem)
  omega

/-- What the lookup must keep is in use after the four allocations of NewEngine. -/
theorem lookup_busy (idle : ∀ x, alive x → Busy 0 x) : ∀ x,
    duringLookup alive old (spot 0) (spot 55) (spot 61) (spot 3070) x → Busy 6070 x := by
  rintro x (mine | ⟨low, high⟩)
  · exact busy_object (k := 3070) (n := 24 * 1000) (busy_object (k := 61) (n := 24 * 1003)
      (busy_objects idle) (by decide)) (by decide) x mine
  rw [BitVec.toNat_sub, lookup_nat] at low high
  refine ⟨.inr (by omega), fun mine => ?_⟩
  have := records mine
  omega

/-- The requests for a push take at most 11 words of the arena. -/
theorem rest_place (rest : Rest permissions respond s w) (used : arena.used s.mem = 6070)
    (cached : writerAssert.Cached permissions arena.heap s.mem) :
    (6070 ≤ arena.used w.mem ∧ arena.used w.mem ≤ 6081) ∧
      writerAssert.Cached permissions arena.heap w.mem := by
  rcases rest with rfl | ⟨_, _, _, _, _, few, push⟩
  · exact ⟨by omega, cached⟩
  exact push_place push used (by decide) few

private theorem busy_more {j : Nat} (h : Busy j x) (le : j ≤ k) : Busy k x :=
  ⟨by have := h.1; omega, h.2⟩

/-- The runtime allocates the table, also after the requests for a push. -/
theorem offers_tables (used : arena.used m = 0) (idle : ∀ x, alive x → Busy 0 x)
    (few : n.toNat ≤ 2 ^ 15) : OffersTables permissions alive respond old fs r f m n := by
  intro vm pair main alt s w via rest t run call
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, count, cached⟩ := stacks_place used via idle
  obtain ⟨range, -⟩ := rest_place rest count cached
  obtain ⟨-, -, resumes, new⟩ := table_answered (frozen_used run) (by omega)
    (fun x mine => busy_more (lookup_busy idle x mine) range.1) call
  exact ⟨_, rfl, resumes, new⟩

/-- The runtime allocates the table. -/
theorem gives_tables (used : arena.used m = 0) (few : n.toNat ≤ 2 ^ 15) :
    GivesTables permissions lasts respond old fs r f m n :=
  (offers_tables used (fun _ => lasts_busy) few).gives

/-- The table lies behind the words that are in use before it. -/
theorem asked_place (used : arena.used m = 0) (idle : ∀ x, alive x → Busy 0 x)
    (few : n.toNat ≤ 2 ^ 15)
    (first : ViaStacks permissions alive respond old fs vm pair main alt r f m s)
    (rest : Rest permissions respond s w)
    (via : ViaTable permissions (duringLookup alive old vm pair main alt) respond (lookup old) g
      fs n q w u) :
    (vm = spot 0 ∧ pair = spot 55 ∧ main = spot 61 ∧ alt = spot 3070) ∧
      (6070 ≤ arena.used w.mem ∧ arena.used w.mem ≤ 6081) ∧ q = spot (arena.used w.mem) ∧
        arena.used u.mem = arena.used w.mem + n.toNat ∧
          writerAssert.Cached permissions arena.heap u.mem := by
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, count, cached⟩ := stacks_place used first idle
  obtain ⟨range, -⟩ := rest_place rest count cached
  have cached := table_cached via (by omega)
  obtain ⟨a, b, run, call, reply, -, at_, -, rest⟩ := via
  obtain rfl := Option.some.inj reply
  obtain ⟨place, after, -⟩ := table_answered (frozen_used run) (by omega)
    (fun x mine => busy_more (lookup_busy idle x mine) range.1) call
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, range, at_.symm.trans place, (frozen_used rest).trans after, cached⟩

/-- The table lies behind the four objects. -/
theorem table_place (used : arena.used m = 0) (few : n.toNat ≤ 2 ^ 15)
    (first : ViaStacks permissions lasts respond old fs vm pair main alt r f m s)
    (via : ViaTable permissions (duringLookup lasts old vm pair main alt) respond (lookup old) g
      fs n q s u) :
    (vm = spot 0 ∧ pair = spot 55 ∧ main = spot 61 ∧ alt = spot 3070 ∧ q = spot 6070) ∧
      arena.used u.mem = 6070 + n.toNat ∧ writerAssert.Cached permissions arena.heap u.mem := by
  obtain ⟨-, count, -⟩ := stacks_place used first fun _ => lasts_busy
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, -, place, after, cached⟩ :=
    asked_place used (fun _ => lasts_busy) few first (.inl rfl) via
  rw [count] at place after
  exact ⟨⟨rfl, rfl, rfl, rfl, place⟩, after, cached⟩

private theorem fetch_reply (call : FetchCall permissions m (lookup old) g fs fetchAt obj row s) :
    next arena s = ret s obj 0 0 s.mem := by
  unfold next
  dsimp only
  rw [call.pc]
  iterate 16 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl, call.self]

/-- The fetcher returns its object, the record of the output. -/
theorem offers_outputs :
    OffersOutputs permissions alive respond old fs r f m n row obj fetchAt obj :=
  fun _ _ _ _ _ _ _ _ _ _ _ s _ call => ⟨_, rfl, by
    rw [fetch_reply call]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, by
    rw [fetch_reply call]
    rfl⟩

/-- The same for a native program. -/
theorem gives_outputs : GivesOutputs permissions lasts respond old fs r f m n row obj fetchAt obj :=
  offers_outputs.gives

/-- The fetcher changes no byte of the memory. -/
theorem fetch_place (via : ViaFetch permissions protect respond m (lookup old) g fs fetchAt obj row
      out u t) (cached : writerAssert.Cached permissions arena.heap u.mem) :
    arena.used t.mem = arena.used u.mem ∧ writerAssert.Cached permissions arena.heap t.mem := by
  obtain ⟨a, b, run, call, reply, -, -, rest⟩ := via
  obtain rfl := Option.some.inj reply
  rw [fetch_reply call] at rest
  have same : arena.used a.mem = arena.used u.mem := frozen_used run
  have valid : writerAssert.Cached permissions arena.heap a.mem := cached_frozen run cached
  exact ⟨(frozen_used rest).trans same, cached_frozen rest valid⟩

end BtcLean.Impl.ISA.X86.Model
