import BtcLean.Impl.ISA.RV64.EngineStackCall
import BtcLean.Impl.ISA.RV64.EngineStacks
import BtcLean.Impl.ISA.RV64.GoRuntimeExists
import BtcLean.Impl.ISA.RV64.Responds
import BtcLean.Impl.ISA.RV64.SpendHeapStage

/-!
  # The allocations of the engine with a concrete runtime on RV64

  The P2SH theorems assume that the Go runtime answers the four allocations of
  NewEngine, and that the returned state is ready for Execute. The library of
  simple functions gives these answers.

  Checked claims:
  * The library is the library of a responder.
  * It answers every request for an object of a known type and every request
    for a stack, with storage inside the arena.
  * After each answer and after each run of checked code, all earlier objects
    are still in use and the stated room is left.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime

variable {K : Word → Prop} {room n cap : Nat} {m : Memory} {s t start stop : State}
  {sp g link typ ptr : Word} {desc : Array (BitVec 8)}

open Classical in
/-- What an answer to an allocation gives. -/
structure Granted (K : Word → Prop) (room : Nat) (sp : Word) (n : Nat) (s t : State) : Prop where
  /-- It returns to the caller. -/
  back : Next.Resumes K s t
  /-- The storage is new. -/
  fresh : Allocated access K sp (t.regs 10) n
  /-- It lies in the arena. -/
  within : Within (t.regs 10) n
  /-- The new object is in use. -/
  stage : Stage (withObject K (t.regs 10) n) (room - arena.strict.charge n) t.mem

/-- What the bump allocator gives for a request that fits. -/
theorem granted {f : Nat → BitVec 8} {two three : Word} (h : Stage K room s.mem)
    (pos : 0 < n) (left : arena.strict.charge n ≤ room)
    (high : arena.floor ≤ sp.toNat ∧ sp.toNat + 296 ≤ 2 ^ 64) :
    Granted K room sp n s (ret s (arena.top s.mem) two three (arena.take s.mem n f)) := by
  have fits := left.trans h.room
  obtain ⟨lined, read, write, fresh, live, -, effect⟩ :=
    take_spec (p := access) (sp := sp) (rs := []) usable fits f
  have wide := fits.trans GoBump.strict_le
  change 8 * ((n + 7) / 8) ≤ 8 * (0x100000 - arena.used s.mem) at wide
  have small : arena.used s.mem ≤ 0x100000 := min_le_left _ _
  have at_ : (arena.top s.mem).toNat = 0x10000100 + 8 * arena.used s.mem := by
    rw [GoBump.top, word, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by change 0x10000100 + 8 * _ < _; omega)
  have within : Within (arena.top s.mem) n := ⟨by omega, by omega⟩
  change 0x20000000 ≤ sp.toNat ∧ _ at high
  have miss {x : Word} (used : arena.strict.live s.mem x) : ¬(x - arena.top s.mem).toNat < n := by
    intro hit
    refine fresh _ hit ?_
    rwa [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  refine ⟨⟨rfl, rfl, rfl, fun x k => ?_⟩, ⟨⟨fun zero => ?_, read, read.1, fun i hi k => ?_⟩, write,
    lined, fun i hi => ?_⟩, within, fun x k => ?_, fun x k => ?_, ?_⟩
  · change arena.take s.mem n f x = s.mem x
    rw [GoBump.take, ite_eq_right (miss (h.live x k)), GoBump.settle_off (h.user x k)]
  · rw [show arena.top s.mem = 0 from zero] at at_
    change (0 : Nat) = _ at at_
    omega
  · exact fresh i hi (h.live _ k)
  · change n ≤ (sp + BitVec.ofNat 64 i - arena.top s.mem).toNat
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rcases k with old | ⟨i, hi, rfl⟩
    · exact effect.grown.live x (h.live x old)
    · exact live i hi
  · rcases k with old | ⟨i, hi, rfl⟩
    · exact h.user x old
    · exact fun mine => fresh i hi (arena.strict.self _ _ mine)
  · have more := effect.grown.room
    have := h.room
    change _ ≤ arena.strict.room (arena.take s.mem n f)
    omega

/-- The reply for a known plan. -/
theorem respond_plan {x y z : Word} {f : Nat → BitVec 8}
    (eq : plan arena s = (n, ret s x y z (arena.take s.mem n f)))
    (left : arena.strict.charge n ≤ arena.strict.room s.mem) :
    respond s = some (ret s x y z (arena.take s.mem n f)) := by
  have fits : Fits arena s := by
    unfold Fits
    rw [eq]
    exact ⟨left, kept_take left f⟩
  rw [respond, ite_eq_left fits, eq]

variable (h : Stage K room start.mem)
  (high : arena.floor ≤ sp.toNat ∧ sp.toNat + 296 ≤ 2 ^ 64)

include h high

/-- The library answers a request for an object. -/
theorem object_runtime (size : object typ = n) (pos : 0 < n)
    (left : arena.strict.charge n ≤ room) :
    ObjectRuntime access K respond start sp g link typ desc n := by
  intro s path call
  have now := h.run path
  have eq := plan_object (A := arena) (n := n) call.1 (by rw [call.2.2.2.2.1, size])
  have done := granted (f := fun _ => 0) (two := 0) (three := 0) now pos left high
  exact ⟨_, respond_plan eq (left.trans now.room), done.back, done.fresh⟩

/-- After an object was returned, it is in use. -/
theorem object_stage (via : ViaObject access K respond sp g link typ desc n ptr start stop)
    (size : object typ = n) (pos : 0 < n) (left : arena.strict.charge n ≤ room) :
    Within ptr n ∧ Stage (withObject K ptr n) (room - arena.strict.charge n) stop.mem := by
  obtain ⟨s, t, path, call, answer, -, rfl, -, rest⟩ := via
  have now := h.run path
  have eq := plan_object (A := arena) (n := n) call.1 (by rw [call.2.2.2.2.1, size])
  have done := granted (f := fun _ => 0) (two := 0) (three := 0) now pos left high
  obtain rfl := Option.some.inj (answer.symm.trans (respond_plan eq (left.trans now.room)))
  exact ⟨done.within, done.stage.run rest⟩

omit h high in
private theorem stack_plan (call : StackCall access sp g link cap s) :
    plan arena s = (24 * cap, ret s (arena.top s.mem) 0 0
      (arena.take s.mem (24 * cap) fun _ => 0)) := by
  obtain ⟨pc, -, -, -, elem, -, size, -, -, -, -, -, fits⟩ := call
  refine plan_slice pc ?_
  rw [elem, size, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    show width btcdRV64ByteSliceTypeBase = 24 by decide]

/-- The library answers a request for a stack. -/
theorem stack_runtime (pos : 0 < cap) (left : arena.strict.charge (24 * cap) ≤ room) :
    StackRuntime access K respond start sp g link cap := by
  intro s path call
  have now := h.run path
  have done := granted (f := fun _ => 0) (two := 0) (three := 0) now
    (Nat.mul_pos (by decide) pos) left high
  exact ⟨_, respond_plan (stack_plan call) (left.trans now.room), done.back, done.fresh⟩

/-- After a stack was returned, it is in use. -/
theorem stack_stage (via : ViaStack access K respond sp g link cap ptr start stop)
    (pos : 0 < cap) (left : arena.strict.charge (24 * cap) ≤ room) :
    Within ptr (24 * cap) ∧
      Stage (withObject K ptr (24 * cap)) (room - arena.strict.charge (24 * cap)) stop.mem := by
  obtain ⟨s, t, path, call, answer, -, rfl, -, rest⟩ := via
  have now := h.run path
  have done := granted (f := fun _ => 0) (two := 0) (three := 0) now
    (Nat.mul_pos (by decide) pos) left high
  obtain rfl := Option.some.inj
    (answer.symm.trans (respond_plan (stack_plan call) (left.trans now.room)))
  exact ⟨done.within, done.stage.run rest⟩

end BtcLean.Impl.ISA.RV64.Example
