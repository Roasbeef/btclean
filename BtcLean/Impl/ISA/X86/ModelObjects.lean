import BtcLean.Impl.ISA.X86.EngineWidthOne
import BtcLean.Impl.ISA.X86.ModelRuntime

/-!
  # The objects of the engine in the example

  The engine allocates itself, the pair of script slices and both stacks. The
  example runtime places them one after the other at the start of the arena.

  Checked claims:
  * The runtime answers all four requests of the engine.
  * The four objects have fixed addresses, and the counter has a fixed value
    when the engine is ready.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (withObject roots)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.Services (next ret object width)

variable {s t u start stop : State} {m : Memory} {n k cap : Nat} {x g fs link type ptr : Word}
  {protect : Word → Prop} {desc : Array (BitVec 8)} {r : Nat → Word} {f : Flags}
  {vm pair main alt script len size : Word} {alive : Word → Prop}

/-- The address of the word `k` of the arena. -/
def spot (k : Nat) : Word := word (0x4000000 + 8 * k)

/-- What the address is as a number. -/
theorem spot_nat (few : k ≤ 0xf1fff800000) : (spot k).toNat = 0x4000000 + 8 * k := by
  rw [spot, word, BitVec.toNat_ofNat]
  omega

/-- The bytes that the caller relies on are in use from the start. -/
theorem busy_live (h : live x) : Busy 0 x := by
  rcases h with ⟨low, free⟩ | high
  · exact ⟨.inl (by omega), free⟩
  refine ⟨.inr (by omega), fun mine => ?_⟩
  have := records mine
  omega

/-- A new object is in use from now on. -/
theorem busy_object (busy : ∀ x, protect x → Busy k x) (few : k + (n + 7) / 8 ≤ 0xf1fff800000) :
    ∀ x, withObject protect (spot k) n x → Busy (k + (n + 7) / 8) x := by
  rintro x (old | ⟨i, lt, rfl⟩)
  · obtain ⟨place, free⟩ := busy x old
    exact ⟨by omega, free⟩
  have at_ : (spot k + BitVec.ofNat 64 i).toNat = 0x4000000 + 8 * k + i := by
    rw [BitVec.toNat_add, spot_nat (by omega), BitVec.toNat_ofNat]
    omega
  refine ⟨.inl (by omega), fun mine => ?_⟩
  have := records mine
  omega

/-- The answer to a request for `n` bytes. -/
private theorem answered (used : arena.used s.mem = k) (few : k + (n + 7) / 8 ≤ 0xf1fff800000)
    (busy : ∀ x, protect x → Busy k x) (eq : next arena s = ret s (arena.top s.mem) (word n)
      (word n) (arena.take s.mem n fun _ => 0)) :
    (next arena s).regs 0 = spot k ∧ arena.used (next arena s).mem = k + (n + 7) / 8 ∧
      Next.Resumes protect s (next arena s) ∧
      Allocated permissions protect old ((next arena s).regs 0) n := by
  obtain ⟨top, after, keeps, storage, write, -⟩ := fresh used few busy fun _ => 0
  rw [eq]
  refine ⟨?_, after, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, keeps⟩, storage, write, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [spot_nat (by omega)]
    exact top
  · change (arena.top s.mem).toNat % 8 = 0
    omega
  change DisjointRead (arena.top s.mem) n old 296
  have place : old.toNat = 0x7d0000000000 := rfl
  exact apart (by omega) (by omega) (.inl (by omega))

private theorem object_reply (call : ObjectCall permissions old g fs link type desc n s)
    (size : object type = n) : next arena s = ret s (arena.top s.mem) (word n) (word n)
      (arena.take s.mem n fun _ => 0) := by
  obtain ⟨pc, -, -, -, -, -, -, -, -, kind, -⟩ := call
  unfold next
  dsimp only
  rw [pc]
  iterate 3 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl, kind, size]

private theorem slice_reply (call : StackCall permissions old g fs link cap s) :
    next arena s = ret s (arena.top s.mem) (word (24 * cap)) (word (24 * cap))
      (arena.take s.mem (24 * cap) fun _ => 0) := by
  obtain ⟨pc, -, -, -, -, -, -, -, -, kind, -, number, -, -, -, -, -, small⟩ := call
  unfold next
  dsimp only
  rw [pc]
  iterate 2 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl, kind, number, show width btcdAMD64ByteSliceTypeBase = 24 by decide,
    word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The runtime answers a request for an object. -/
theorem object_runtime (used : arena.used start.mem = k) (few : k + (n + 7) / 8 ≤ 0xf1fff800000)
    (busy : ∀ x, protect x → Busy k x) (size : object type = n) :
    ObjectRuntime permissions protect respond start old g fs link type desc n :=
  fun s run call => by
    obtain ⟨-, -, resumes, new⟩ := answered ((frozen_used run).trans used) few busy
      (object_reply call size)
    exact ⟨_, rfl, resumes, new⟩

/-- Each answer to a request for an object is the next free address. -/
theorem object_place
    (via : ViaObject permissions protect respond old g fs link type desc n ptr start stop)
    (used : arena.used start.mem = k) (few : k + (n + 7) / 8 ≤ 0xf1fff800000)
    (busy : ∀ x, protect x → Busy k x) (size : object type = n) :
    ptr = spot k ∧ arena.used stop.mem = k + (n + 7) / 8 := by
  obtain ⟨s, t, run, call, reply, -, at_, -, rest⟩ := via
  obtain rfl := Option.some.inj reply
  obtain ⟨place, after, -⟩ := answered ((frozen_used run).trans used) few busy
    (object_reply call size)
  exact ⟨at_.symm.trans place, (frozen_used rest).trans after⟩

/-- The runtime answers a request for a stack. -/
theorem stack_runtime (used : arena.used start.mem = k)
    (few : k + (24 * cap + 7) / 8 ≤ 0xf1fff800000)
    (busy : ∀ x, protect x → Busy k x) :
    StackRuntime permissions protect respond start old g fs link cap :=
  fun s run call => by
    obtain ⟨-, -, resumes, new⟩ := answered ((frozen_used run).trans used) few busy
      (slice_reply call)
    exact ⟨_, rfl, resumes, new⟩

/-- Each answer to a request for a stack is the next free address. -/
theorem stack_place
    (via : ViaStack permissions protect respond old g fs link cap ptr start stop)
    (used : arena.used start.mem = k) (few : k + (24 * cap + 7) / 8 ≤ 0xf1fff800000)
    (busy : ∀ x, protect x → Busy k x) :
    ptr = spot k ∧ arena.used stop.mem = k + (24 * cap + 7) / 8 := by
  obtain ⟨s, t, run, call, reply, -, at_, -, rest⟩ := via
  obtain rfl := Option.some.inj reply
  obtain ⟨place, after, -⟩ := answered ((frozen_used run).trans used) few busy
    (slice_reply call)
  exact ⟨at_.symm.trans place, (frozen_used rest).trans after⟩

private theorem engine_size : object btcdAMD64EngineTypeBase = 440 := by decide

private theorem pair_size : object btcdAMD64ScriptPairTypeBase = 48 := by decide

private theorem busy_vm (idle : ∀ x, alive x → Busy 0 x) :
    ∀ x, withObject alive (spot 0) 440 x → Busy 55 x := busy_object idle (by decide)

/-- The bytes that NewEngine protects are in use after the second allocation. -/
theorem busy_objects (idle : ∀ x, alive x → Busy 0 x) :
    ∀ x, roots alive (spot 0) (spot 55) x → Busy 61 x := busy_object (busy_vm idle) (by decide)

private theorem busy_main (idle : ∀ x, alive x → Busy 0 x) : ∀ x,
    withObject (roots alive (spot 0) (spot 55)) (spot 61) (24 * 1003) x → Busy 3070 x :=
  busy_object (busy_objects idle) (by decide)

/-- The runtime allocates the engine and the pair of script slices. -/
theorem objects (used : arena.used m = 0)
    (idle : ∀ x, alive x → Busy 0 x := by exact fun _ => busy_live) :
    Objects permissions alive respond old fs r f m :=
  ⟨object_runtime (k := 0) used (by decide) idle engine_size, fun vm s via => by
    obtain ⟨rfl, after⟩ := object_place via used (by decide) idle engine_size
    exact object_runtime (k := 55) after (by decide) (busy_vm idle) pair_size⟩

/-- The addresses of the engine and of the pair. -/
theorem pair_place (used : arena.used m = 0)
    (via : ViaPair permissions alive respond old fs vm pair r f m t)
    (idle : ∀ x, alive x → Busy 0 x := by exact fun _ => busy_live) :
    vm = spot 0 ∧ pair = spot 55 ∧ arena.used t.mem = 61 := by
  obtain ⟨s, one, two⟩ := via
  obtain ⟨rfl, after⟩ := object_place one used (by decide) idle engine_size
  obtain ⟨rfl, last⟩ := object_place (k := 55) two after (by decide) (busy_vm idle) pair_size
  exact ⟨rfl, rfl, last⟩

/-- The runtime allocates both stacks. -/
theorem allocations (used : arena.used m = 0)
    (idle : ∀ x, alive x → Busy 0 x := by exact fun _ => busy_live) :
    StackAllocations permissions alive respond old fs r f m := fun vm pair u via => by
  obtain ⟨rfl, rfl, after⟩ := pair_place used via idle
  refine ⟨stack_runtime (k := 61) after (by decide) (busy_objects idle), fun main v via => ?_⟩
  obtain ⟨rfl, last⟩ := stack_place (k := 61) via after (by decide) (busy_objects idle)
  exact stack_runtime (k := 3070) last (by decide) (busy_main idle)

/-- After the answer to a request for a stack the caches are valid. -/
private theorem stack_cached
    (via : ViaStack permissions protect respond old g fs link cap ptr start stop)
    (few : arena.used start.mem + (24 * cap + 7) / 8 ≤ 0xf1fff800000) :
    writerAssert.Cached permissions arena.heap stop.mem := by
  obtain ⟨s, t, run, call, reply, -, -, -, rest⟩ := via
  obtain rfl := Option.some.inj reply
  refine cached_frozen rest ?_
  rw [slice_reply call]
  refine arena.take_cached usable.1 ?_ _
  have := frozen_used run
  change 8 * ((24 * cap + 7) / 8) ≤ 8 * (0xf1fff800000 - arena.used s.mem)
  omega

/-- The addresses of the four objects at the last answer of the runtime. The
counter is known, and the caches are valid. -/
theorem stacks_place (used : arena.used m = 0)
    (via : ViaStacks permissions alive respond old fs vm pair main alt r f m t)
    (idle : ∀ x, alive x → Busy 0 x := by exact fun _ => busy_live) :
    (vm = spot 0 ∧ pair = spot 55 ∧ main = spot 61 ∧ alt = spot 3070) ∧
      arena.used t.mem = 6070 ∧ writerAssert.Cached permissions arena.heap t.mem := by
  obtain ⟨u, v, via, one, two⟩ := via
  obtain ⟨rfl, rfl, after⟩ := pair_place used via idle
  obtain ⟨rfl, next⟩ := stack_place (k := 61) one after (by decide) (busy_objects idle)
  obtain ⟨rfl, final⟩ := stack_place (k := 3070) two next (by decide) (busy_main idle)
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, final, stack_cached two (by rw [next]; decide)⟩

/-- The addresses of all four objects, and the counter of the ready engine. -/
theorem returned_place (used : arena.used m = 0)
    (back : Returned permissions alive respond old fs vm pair main alt r f m script len size t)
    (idle : ∀ x, alive x → Busy 0 x := by exact fun _ => busy_live) :
    (vm = spot 0 ∧ pair = spot 55 ∧ main = spot 61) ∧ arena.used t.mem = 6070 := by
  obtain ⟨before, via, -, last, -⟩ := back
  obtain ⟨⟨rfl, rfl, rfl, -⟩, final, -⟩ := stacks_place used via idle
  exact ⟨⟨rfl, rfl, rfl⟩, (frozen_used (.single last)).trans final⟩

end BtcLean.Impl.ISA.X86.Model
