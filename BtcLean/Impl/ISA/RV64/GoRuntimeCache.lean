import BtcLean.Impl.ISA.RV64.GoRuntimeCalls
import BtcLean.Impl.ISA.RV64.SigCacheTools

/-!
  # The example runtime serves btcd's signature cache on RV64

  The signature cache of an engine is an object that goroutines share. Its
  methods call a lock and a map of the Go runtime. In the example runtime the
  lock is always free, and the map finds nothing and forgets every entry. The
  gap behind the arena has the place for a new entry.

  Checked claims:
  * The library that serves all other calls of a spend also meets every
    contract that Exists and Add need.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word Memory State storeLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.SigCache (CacheTools)

set_option maxRecDepth 32768

variable {own : Library} {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop}
  {start : Memory} {s : State} {d fee slots : Nat} {sc M first : Word}
  {f : Word × Array (BitVec 8)} {args : State → Prop} {result : State → State → Prop}

/-- Skip the cases of the runtime for other addresses. -/
local macro "plan_at" pc:term : tactic => `(tactic| (
  unfold plan
  dsimp only
  rw [$pc:term]
  repeat rw [ite_eq_right (by decide)]))

/-- The planned reply of a function without effect. -/
local macro "quiet_at" pc:term : tactic => `(tactic| (
  plan_at $pc
  rw [ite_eq_left (by decide)]))

/-- A function that returns three words and leaves the memory alone meets its
contract. -/
private theorem still
    (eq : ∀ s : State, s.pc = f.1 → plan A s = some (0, ret s first 0 0 s.mem))
    (right : ∀ s : State, result s (ret s first 0 0 s.mem)) :
    Asks p (library own p A) A.strict d fee slots f args result :=
  fun _ _ s enter _ _ => answer (eq s enter.pc) free kept_same
    ⟨⟨rfl, rfl, rfl⟩, right s⟩

/-- Such a reply spares all memory. -/
private theorem spared {rs : Word → List (Word × Nat)} (s : State) :
    Spares p A.strict fee rs s (ret s first 0 0 s.mem) := GoEffect.refl.weaken (Nat.zero_le _)

/-- The library meets every contract that Exists and Add need. -/
theorem cache_tools (u : Usable p A) (slot : SigCache.Slot p A.strict (word (A.low + 8 * A.size))) :
    CacheTools p (library own p A) A.strict d fee sc M where
  enter s pc call := answer (by plan_at pc; rw [ite_eq_left rfl]) free
    (kept_range u (added_reply 31 5 6 s).mem call.write.2) (added_reply ..)
  leave s pc call := answer (by plan_at pc; rw [ite_eq_left rfl]) free
    (kept_range u (added_reply 31 6 5 s).mem call.write.2) (added_reply ..)
  wait := still (fun s pc => by quiet_at pc) spared
  wake := still (fun s pc => by quiet_at pc) spared
  lock := still (fun s pc => by quiet_at pc) spared
  unlock := still (fun s pc => by quiet_at pc) spared
  find _ _ := still (first := word (A.low + 8 * A.size))
    (fun s pc => by plan_at pc; rw [ite_eq_left (.inl rfl)]) fun s =>
    ⟨spared s, slot.aligned, slot.read, fun bad => (bad (by simp [ret])).elim⟩
  next _ _ s enter _ _ := by
    have writes : Changes [(s.regs 2 + word 120, 8)] s.mem (storeLE 8 s.mem (s.regs 2 + 120) 0) :=
      .store (base := s.regs 2 + word 120) (off := 0) (List.mem_singleton_self _) (by decide)
        (BitVec.add_zero _).symm _ _
    refine answer (t := ret s 0 0 0 (storeLE 8 s.mem (s.regs 2 + 120) 0))
      (by plan_at enter.pc; rw [ite_eq_left rfl]) free
      (kept_range u writes (slot_own enter (by decide)))
      ⟨⟨rfl, rfl, rfl⟩, ?_, fun bad => absurd (Method.read_word _ _ _) bad⟩
    refine ((stacked (off := 120) (k := 8) enter (by decide) writes).mono fun r one => ?_).weaken
      (Nat.zero_le _)
    obtain rfl := List.mem_singleton.mp one
    exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, show 0 + 8 ≤ 96 by decide⟩
  delete := still (fun s pc => by quiet_at pc) spared
  assign _ _ _ _ _ := still (first := word (A.low + 8 * A.size))
    (fun s pc => by plan_at pc; rw [ite_eq_left (.inr rfl)]) fun s => ⟨spared s, slot⟩
  barrier := still (fun s pc => by quiet_at pc) spared

end BtcLean.Impl.ISA.RV64.Runtime
