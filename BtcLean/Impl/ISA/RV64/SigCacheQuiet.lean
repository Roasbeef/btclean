import BtcLean.Impl.ISA.RV64.MethodTactic
import BtcLean.Impl.ISA.RV64.SigCacheTools

/-!
  # A runtime that meets the needs of btcd's signature cache on RV64

  The contracts for the lock and the map of the cache speak about code that is
  not part of the proof. This module gives a simple runtime that meets all of
  them at once, so they do not contradict each other. It runs with one
  goroutine and with a map that finds nothing and forgets every entry.

  Checked claims:
  * One library serves the atomic additions, the lock and the map of the cache.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory State storeLE)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

/-- A function returns with register 10 at the place of an entry and with
nothing found. The start of an iteration stores nil as the address of the
key. -/
def quietReply (seat : Word) (s : State) : State where
  pc := s.regs 1
  regs i := if i = 10 then seat else if i = 11 then 0 else s.regs i
  mem := if s.pc = btcdRV64MapIterStartBase then storeLE 8 s.mem (s.regs 2 + 120) 0 else s.mem

/-- This runtime executes an atomic addition alone, and its functions return at
once. -/
def quiet (p : Permissions) (seat : Word) : Library where
  ready _ := True
  reply s t := (∀ rd rs rt, AtomicCall p rd rs rt s → (atomicLibrary p).reply s t) ∧
    ((¬∃ rd rs rt, AtomicCall p rd rs rt s) → t = quietReply seat s)

variable {p : Permissions} {H : GoHeap} {d fee slots : Nat} {seat sc M : Word}
  {f : Word × Array (BitVec 8)} {args : State → Prop} {result : State → State → Prop}

/-- An atomic addition does not start with the first byte of a function. -/
private theorem head {rd rs rt : Nat} {s : State} (h : AtomicCall p rd rs rt s) :
    s.mem s.pc &&& 0x7f = 0x2f := by
  have first := h.code 0 (by exact Nat.zero_lt_succ 3)
  rw [BitVec.add_zero] at first
  simp only [atomicAdd, wordBytes, List.getElem!_toArray, List.getElem!_cons_zero, atomicWord,
    BitVec.ofNat_add, BitVec.ofNat_mul] at first
  rw [first]
  generalize BitVec.ofNat 32 rt = a
  generalize BitVec.ofNat 32 rs = b
  generalize BitVec.ofNat 32 rd = c
  bv_decide

/-- A function serves its calls if the reply at once is right. -/
private theorem asks (loads : 0 < f.2.size ∧ f.2[0]! &&& 0x7f ≠ 0x2f)
    (right : ∀ (I : Word → Prop) (start : Memory) (s : State),
      GoEnter p H d slots f.1 f.2 I start s → args s → result s (quietReply seat s)) :
    Asks p (quiet p seat) H d fee slots f args result := by
  intro I start s enter given _
  have none : ¬∃ rd rs rt, AtomicCall p rd rs rt s := by
    rintro ⟨rd, rs, rt, call⟩
    have first := enter.loaded 0 loads.1
    rw [BitVec.add_zero, ← enter.pc] at first
    exact loads.2 (first ▸ head call)
  exact ⟨trivial, ⟨_, fun rd rs rt call => (none ⟨rd, rs, rt, call⟩).elim, fun _ => rfl⟩,
    fun t reply => by rw [reply.2 none]; exact ⟨⟨rfl, rfl, rfl⟩, right I start s enter given⟩⟩

/-- A function other than the start of an iteration changes no memory. -/
private theorem still {I : Word → Prop} {start : Memory} {s : State} {rs : Word → List (Word × Nat)}
    (enter : GoEnter p H d slots f.1 f.2 I start s) (other : f.1 ≠ btcdRV64MapIterStartBase) :
    Spares p H fee rs s (quietReply seat s) := by
  have same : (quietReply seat s).mem = s.mem := ite_eq_right (enter.pc ▸ other)
  unfold Spares
  rw [same]
  exact GoEffect.refl.weaken (Nat.zero_le _)

/-- This runtime meets every contract that Exists and Add need. -/
theorem quiet_tools (slot : Slot p H seat) : CacheTools p (quiet p seat) H d fee sc M where
  atomic rd rs rt s call := by
    obtain ⟨_, ⟨t, reply⟩, right⟩ := atomicLibrary_atomics p rd rs rt s call
    have one : ∃ rd rs rt, AtomicCall p rd rs rt s := ⟨rd, rs, rt, call⟩
    exact ⟨trivial, ⟨t, fun _ _ _ _ => reply, fun none => (none one).elim⟩,
      fun t both => right t (both.1 rd rs rt call)⟩
  wait := asks (by decide) fun _ _ _ enter _ => still enter (by decide)
  wake := asks (by decide) fun _ _ _ enter _ => still enter (by decide)
  lock := asks (by decide) fun _ _ _ enter _ => still enter (by decide)
  unlock := asks (by decide) fun _ _ _ enter _ => still enter (by decide)
  find _ _ := asks (by decide) fun _ _ _ enter _ =>
    ⟨still enter (by decide), slot.aligned, slot.read, fun bad => (bad (by simp [quietReply])).elim⟩
  next := asks (by decide) fun _ _ s enter _ => by
    have mem : (quietReply seat s).mem = storeLE 8 s.mem (s.regs 2 + 120) 0 :=
      ite_eq_left enter.pc
    refine ⟨?_, fun bad => absurd ?_ bad⟩
    · unfold Spares
      rw [mem]
      refine (enter.frame.own (l := 120) (n := 8) (show 120 + 8 ≤ 344 by decide)
        ⟨_, .head _, 0, ?_, show 0 + 8 ≤ 96 by decide⟩
        (.store (off := 0) (List.mem_singleton_self _) (by omega) ?_ _ _)).weaken (Nat.zero_le _)
      · exact (BitVec.add_zero _).symm
      · exact (BitVec.add_zero _).symm
    rw [mem]
    exact Method.read_word _ _ _
  delete := asks (by decide) fun _ _ _ enter _ => still enter (by decide)
  assign _ _ _ _ _ := asks (by decide) fun _ _ _ enter _ => ⟨still enter (by decide), slot⟩
  barrier := asks (by decide) fun _ _ _ enter _ => still enter (by decide)

end BtcLean.Impl.ISA.RV64.SigCache
