import BtcLean.Impl.ISA.RV64.ExecuteDropRuntime
import BtcLean.Impl.ISA.RV64.SpendHeap

/-!
  # The error values of the engine with a concrete runtime on RV64

  After a signature check the engine converts up to two error values. The
  library of simple functions answers these calls too.

  Checked claims:
  * Everything that is in use and is no record of the runtime can be protected.
  * The library copies each error value to a new object. The object misses the
    296 bytes above the stack pointer, for every stack pointer.
  * After the conversion, all protected bytes are still in use.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime

variable {K : Word → Prop} {room more : Nat} {m heap : Memory} {s start stop : State}
  {link code ptr len x : Word}

/-- The bytes in use, apart from the records of the runtime. -/
def Busy (m : Memory) (x : Word) : Prop := arena.strict.live m x ∧ ¬arena.strict.records x

/-- All of them are held. -/
theorem busy_stage (left : room ≤ arena.strict.room m) : Stage (Busy m) room m :=
  ⟨fun _ h => h.1, fun _ h => h.2, left⟩

/-- What the arena holds is busy. -/
theorem Stage.busy (h : Stage K room m) (x : Word) (k : K x) : Busy m x := ⟨h.live x k, h.user x k⟩

/-- Less room can be claimed. -/
theorem Stage.less (h : Stage K room m) (le : more ≤ room) : Stage K more m :=
  ⟨h.live, h.user, le.trans h.room⟩

/-- A memory with the same records holds the same objects. -/
theorem Stage.same (h : Stage K room m) (eq : ∀ x, arena.strict.records x → heap x = m x) :
    Stage K room heap := by
  obtain ⟨live, left⟩ := arena.strict.view m heap eq
  exact ⟨fun x k => live ▸ h.live x k, h.user, left ▸ h.room⟩

/-- An answer to the conversion of an error value. -/
private theorem boxed (h : Stage K room s.mem) (left : 344 ≤ room)
    (pc : s.pc = btcdRV64ConvTBase) :
    ∃ t, respond s = some t ∧ Next.Resumes K s t ∧
      Spend.Copies K access.readable s.mem t.mem (s.regs 2) (s.regs 11) (t.regs 10) ∧
      Stage K (room - 344) t.mem := by
  have eq := plan_boxed (A := arena) pc
  dsimp only at eq
  generalize gap : skip (arena.top s.mem) (s.regs 2) = free at eq
  have shape : free = 0 ∧ ((arena.top s.mem).toNat + 24 ≤ (s.regs 2).toNat ∨
      (s.regs 2).toNat + 296 ≤ (arena.top s.mem).toNat) ∨
      free = 320 ∧ (s.regs 2).toNat < (arena.top s.mem).toNat + 24 := by
    unfold skip at gap
    split at gap <;> omega
  obtain ⟨n, size⟩ : ∃ n, n = free + 24 := ⟨_, rfl⟩
  rw [← size] at eq
  have charge (n : Nat) : arena.strict.charge n = 8 * ((n + 7) / 8) := rfl
  have fits : arena.strict.charge n ≤ arena.strict.room s.mem := by
    have := h.room
    rw [charge]
    omega
  generalize source : (fun i => s.mem (s.regs 11 + word (i - free))) = f at eq
  obtain ⟨lined, read, -, fresh, -, bytes, effect⟩ :=
    take_spec (p := access) (sp := s.regs 2) (rs := []) usable fits f
  have wide := fits.trans GoBump.strict_le
  change 8 * ((n + 7) / 8) ≤ 8 * (0x100000 - arena.used s.mem) at wide
  have small : arena.used s.mem ≤ 0x100000 := min_le_left _ _
  have at_ : (arena.top s.mem).toNat = 0x10000100 + 8 * arena.used s.mem := by
    rw [GoBump.top, word, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by change 0x10000100 + 8 * _ < _; omega)
  have place : (arena.top s.mem + word free).toNat = (arena.top s.mem).toNat + free := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have inner (i : Nat) : arena.top s.mem + word free + BitVec.ofNat 64 i =
      arena.top s.mem + word (free + i) := by
    rw [BitVec.add_assoc, word, ← BitVec.ofNat_add, word]
  have miss {x : Word} (used : arena.strict.live s.mem x) :
      ¬(x - arena.top s.mem).toNat < n := by
    intro hit
    refine fresh _ hit ?_
    rwa [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  refine ⟨_, respond_plan eq fits, ⟨rfl, rfl, rfl, fun x k => ?_⟩,
    ⟨⟨fun zero => ?_, ⟨?_, fun _ _ => trivial⟩, ⟨?_, fun i hi k => ?_⟩⟩, ?_, fun i hi => ?_,
      fun off small' => ?_⟩, fun x k => effect.grown.live x (h.live x k), h.user, ?_⟩
  · change arena.take s.mem n f x = s.mem x
    rw [GoBump.take, ite_eq_right (miss (h.live x k)), GoBump.settle_off (h.user x k)]
  · rw [show arena.top s.mem + word free = 0 from zero] at place
    change (0 : Nat) = _ at place
    omega
  · change (arena.top s.mem + word free).toNat + 24 ≤ _
    omega
  · change (arena.top s.mem + word free).toNat + 24 ≤ _
    omega
  · change K (arena.top s.mem + word free + BitVec.ofNat 64 i) at k
    rw [inner] at k
    exact fresh (free + i) (by omega) (h.live _ k)
  · change (arena.top s.mem + word free).toNat % 8 = 0
    omega
  · change 296 ≤ (arena.top s.mem + word free + BitVec.ofNat 64 i - s.regs 2).toNat
    rw [BitVec.toNat_sub, BitVec.toNat_add, place, BitVec.toNat_ofNat]
    have := (s.regs 2).isLt
    omega
  · change readLE (arena.take s.mem n f) (arena.top s.mem + word free + off) 8 = _
    have copied := read_copied (m := s.mem) (src := s.regs 11) (size := 24)
      (heap := arena.take s.mem n f) (dst := arena.top s.mem + word free)
      (fun i hi => by
        rw [show word i = BitVec.ofNat 64 i from rfl, inner, bytes (free + i) (by omega),
          ← source]
        dsimp only
        rw [Nat.add_sub_cancel_left, word]) small'
    rwa [show word off.toNat = off from BitVec.eq_of_toNat_eq (by simp [word])] at copied
  · have more := effect.grown.room
    have := h.room
    rw [charge] at more
    change _ ≤ arena.strict.room (arena.take s.mem n f)
    omega

/-- The library answers each conversion of an error value. -/
theorem box_runtime (h : Stage K room start.mem) (left : 344 ≤ room) :
    NewEngine.Runtime access respond K start := by
  intro s path pc _ _ _
  obtain ⟨t, answer, resumes, copy, -⟩ := boxed (h.run path) left pc
  exact ⟨t, answer, resumes, copy⟩

/-- After a conversion, everything protected is still in use. -/
theorem box_stage {protect : Word → Prop} (h : Stage K room start.mem) (left : 344 ≤ room)
    (via : Execute.ViaConversion access protect respond link code ptr len start stop) :
    Stage K (room - 344) stop.mem := by
  obtain ⟨call, back, path, pc, -, -, -, -, -, -, answer, -, -, rest⟩ := via
  obtain ⟨t, same, -, -, done⟩ := boxed (h.run path) left pc
  obtain rfl := Option.some.inj (answer.symm.trans same)
  exact done.run rest

end BtcLean.Impl.ISA.RV64.Example
