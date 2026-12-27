import BtcLean.Impl.ISA.RV64.EngineBuilt
import BtcLean.Impl.ISA.RV64.ModelRuntime

/-!
  # The objects of NewEngine in the example on RV64

  NewEngine allocates the engine, the pair of script slices and both stacks. The runtime of
  the example places them one after the other at the start of the arena.

  Checked claims:
  * The runtime answers all four requests.
  * The four objects have fixed addresses, and the counter has a fixed value when the
    engine is ready.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime (plan ret object width plan_object plan_slice)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {s t start stop : State} {m : Memory} {n k cap : Nat} {x g link type ptr : Word}
  {protect : Word → Prop} {desc : Array (BitVec 8)} {r : Nat → Word}
  {vm pair main alt : Word}

/-- The bytes that the caller relies on are in use from the start. -/
theorem busy_live (h : live x) : Busy 0 x := by
  have at_ : root.toNat = 0xbfffffffffff60 := by decide
  rcases h with ⟨low, free⟩ | high
  · exact ⟨.inl (by omega), free⟩
  refine ⟨.inr (by omega), fun mine => ?_⟩
  have := records mine
  omega

/-- A new object is in use from now on. -/
theorem busy_object (busy : ∀ x, protect x → Busy k x)
    (few : k + (n + 7) / 8 ≤ 7 * 2 ^ 49 - 2 ^ 23) :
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
private theorem answered (used : arena.used s.mem = k) (few : k + (n + 7) / 8 ≤ 7 * 2 ^ 49 - 2 ^ 23)
    (busy : ∀ x, protect x → Busy k x)
    (eq : respond s = some (ret s (arena.top s.mem) 0 0 (arena.take s.mem n fun _ => 0))) :
    ∃ t, respond s = some t ∧ t.regs 10 = spot k ∧ arena.used t.mem = k + (n + 7) / 8 ∧
      arena.Valid t.mem ∧ Next.Resumes protect s t ∧
        Allocated permissions protect root (t.regs 10) n := by
  obtain ⟨top, after, keeps, storage, write, -, valid⟩ := fresh used few busy fun _ => 0
  refine ⟨_, eq, ?_, after, valid, ⟨rfl, rfl, rfl, keeps⟩, storage, write, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [spot_nat (by omega)]
    exact top
  · change (arena.top s.mem).toNat % 8 = 0
    omega
  change DisjointRead (arena.top s.mem) n root 296
  intro j lt
  have place : root.toNat = 0xbfffffffffff60 := by decide
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem planned (one : s.pc ≠ btcdRV64ConcatString4Base) (two : s.pc ≠ btcdRV64ConvTBase)
    (three : s.pc ≠ btcdRV64GrowSliceBase) : answer s = (plan arena s).map (·.2) := by
  unfold answer
  rw [ite_eq_right one, ite_eq_right two, ite_eq_right three]

private theorem object_reply (call : NewEngine.ObjectCall permissions root g link type desc n s)
    (size : object type = n) (used : arena.used s.mem = k)
    (few : k + (n + 7) / 8 ≤ 7 * 2 ^ 49 - 2 ^ 23) :
    respond s = some (ret s (arena.top s.mem) 0 0 (arena.take s.mem n fun _ => 0)) := by
  refine respond_of ?_ (fresh_spares used few _)
  obtain ⟨pc, -, -, -, kind, -⟩ := call
  subst size kind
  rw [planned (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide), plan_object pc rfl,
    Option.map_some]

private theorem slice_reply (call : StackCall permissions root g link cap s)
    (used : arena.used s.mem = k) (few : k + (24 * cap + 7) / 8 ≤ 7 * 2 ^ 49 - 2 ^ 23) :
    respond s = some (ret s (arena.top s.mem) 0 0 (arena.take s.mem (24 * cap) fun _ => 0)) := by
  refine respond_of ?_ (fresh_spares used few _)
  obtain ⟨pc, -, -, -, kind, -, number, -, -, -, -, -, small⟩ := call
  rw [planned (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide),
    plan_slice (n := 24 * cap) pc (by
      rw [kind, number, show width btcdRV64ByteSliceTypeBase = 24 by decide, word,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]), Option.map_some]

/-- The runtime answers a request for an object. -/
theorem object_runtime (used : arena.used start.mem = k)
    (few : k + (n + 7) / 8 ≤ 7 * 2 ^ 49 - 2 ^ 23)
    (busy : ∀ x, protect x → Busy k x) (size : object type = n) :
    ObjectRuntime permissions protect respond start root g link type desc n :=
  fun s run call => by
    obtain ⟨t, reply, -, -, -, resumes, new⟩ := answered ((frozen_used run).trans used) few busy
      (object_reply call size ((frozen_used run).trans used) few)
    exact ⟨t, reply, resumes, new⟩

/-- Each answer to a request for an object is the next free address. -/
theorem object_place
    (via : ViaObject permissions protect respond root g link type desc n ptr start stop)
    (used : arena.used start.mem = k) (few : k + (n + 7) / 8 ≤ 7 * 2 ^ 49 - 2 ^ 23)
    (busy : ∀ x, protect x → Busy k x) (size : object type = n) :
    ptr = spot k ∧ arena.used stop.mem = k + (n + 7) / 8 := by
  obtain ⟨s, t, run, call, reply, -, at_, -, rest⟩ := via
  obtain ⟨u, same, place, after, -⟩ := answered ((frozen_used run).trans used) few busy
    (object_reply call size ((frozen_used run).trans used) few)
  obtain rfl := Option.some.inj (reply.symm.trans same)
  exact ⟨at_.symm.trans place, (frozen_used rest).trans after⟩

/-- The runtime answers a request for a stack. -/
theorem stack_runtime (used : arena.used start.mem = k)
    (few : k + (24 * cap + 7) / 8 ≤ 7 * 2 ^ 49 - 2 ^ 23)
    (busy : ∀ x, protect x → Busy k x) :
    StackRuntime permissions protect respond start root g link cap :=
  fun s run call => by
    obtain ⟨t, reply, -, -, -, resumes, new⟩ := answered ((frozen_used run).trans used) few busy
      (slice_reply call ((frozen_used run).trans used) few)
    exact ⟨t, reply, resumes, new⟩

/-- Each answer to a request for a stack is the next free address. Then the records are
valid. -/
theorem stack_place
    (via : ViaStack permissions protect respond root g link cap ptr start stop)
    (used : arena.used start.mem = k) (few : k + (24 * cap + 7) / 8 ≤ 7 * 2 ^ 49 - 2 ^ 23)
    (busy : ∀ x, protect x → Busy k x) :
    ptr = spot k ∧ arena.used stop.mem = k + (24 * cap + 7) / 8 ∧ arena.Valid stop.mem := by
  obtain ⟨s, t, run, call, reply, -, at_, -, rest⟩ := via
  obtain ⟨u, same, place, after, valid, -⟩ := answered ((frozen_used run).trans used) few busy
    (slice_reply call ((frozen_used run).trans used) few)
  obtain rfl := Option.some.inj (reply.symm.trans same)
  exact ⟨at_.symm.trans place, (frozen_used rest).trans after, valid_frozen rest valid⟩

private theorem engine_size : object btcdRV64EngineTypeBase = 440 := by decide

private theorem pair_size : object btcdRV64ScriptPairTypeBase = 48 := by decide

private theorem busy_vm : ∀ x, withObject live (spot 0) 440 x → Busy 55 x :=
  busy_object (fun _ => busy_live) (by decide)

/-- The bytes that NewEngine protects are in use after the second allocation. -/
theorem busy_objects : ∀ x, roots live (spot 0) (spot 55) x → Busy 61 x :=
  busy_object busy_vm (by decide)

private theorem busy_main :
    ∀ x, withObject (roots live (spot 0) (spot 55)) (spot 61) (24 * 1003) x → Busy 3070 x :=
  busy_object busy_objects (by decide)

/-- The runtime allocates the engine and the pair of script slices. -/
theorem objects (used : arena.used m = 0) : Objects permissions live respond root r m :=
  ⟨object_runtime (k := 0) used (by decide) (fun _ => busy_live) engine_size, fun vm s via => by
    obtain ⟨rfl, after⟩ := object_place via used (by decide) (fun _ => busy_live) engine_size
    exact object_runtime (k := 55) after (by decide) busy_vm pair_size⟩

/-- The address of the engine. -/
theorem engine_place (used : arena.used m = 0)
    (via : ViaObject permissions live respond root (r 27) (btcdRV64NewEngineBase + 226)
      btcdRV64EngineTypeBase btcdRV64EngineType 440 vm ⟨btcdRV64NewEngineBase, r, m⟩ t) :
    vm = spot 0 :=
  (object_place via used (by decide) (fun _ => busy_live) engine_size).1

/-- The addresses of the engine and of the pair. -/
theorem pair_place (used : arena.used m = 0)
    (via : ViaPair permissions live respond root vm pair r m t) :
    vm = spot 0 ∧ pair = spot 55 ∧ arena.used t.mem = 61 := by
  obtain ⟨s, one, two⟩ := via
  obtain ⟨rfl, after⟩ := object_place one used (by decide) (fun _ => busy_live) engine_size
  obtain ⟨rfl, last⟩ := object_place (k := 55) two after (by decide) busy_vm pair_size
  exact ⟨rfl, rfl, last⟩

/-- The runtime allocates both stacks. -/
theorem allocations (used : arena.used m = 0) :
    StackAllocations permissions live respond root r m := fun vm pair u via => by
  obtain ⟨rfl, rfl, after⟩ := pair_place used via
  refine ⟨stack_runtime (k := 61) after (by decide) busy_objects, fun main v via => ?_⟩
  obtain ⟨rfl, last, -⟩ := stack_place (k := 61) via after (by decide) busy_objects
  exact stack_runtime (k := 3070) last (by decide) busy_main

/-- The addresses of the four objects at the last answer of the runtime. The
counter is known, and the records are valid. -/
theorem stacks_place (used : arena.used m = 0)
    (via : ViaStacks permissions live respond root vm pair main alt r m t) :
    (vm = spot 0 ∧ pair = spot 55 ∧ main = spot 61 ∧ alt = spot 3070) ∧
      arena.used t.mem = 6070 ∧ arena.Valid t.mem := by
  obtain ⟨u, v, via, one, two⟩ := via
  obtain ⟨rfl, rfl, after⟩ := pair_place used via
  obtain ⟨rfl, next, -⟩ := stack_place (k := 61) one after (by decide) busy_objects
  obtain ⟨rfl, final, valid⟩ := stack_place (k := 3070) two next (by decide) busy_main
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, final, valid⟩

end BtcLean.Impl.ISA.RV64.Model
