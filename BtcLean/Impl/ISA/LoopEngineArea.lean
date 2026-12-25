import BtcLean.Impl.ISA.LoopHolds

/-!
  # btcd's engine lies outside the stack area

  The words of the engine are inputs, words of the loop or cells of an opcode.
  This module does not depend on the architecture.

  Checked claims:
  * What holds for the inputs and for the owned words holds for the engine, and
    for its fields for the witness program.
  * No byte of the engine lies in the stack area of the loop.
  * The engine is an object in use.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g conds : Word} {I : Word → Prop}
  {ctx : Script.Context} {pl : Place} {room : Nat} {st : Script.ExecState} {start m : Memory}

/-- A property of all parts of the engine is a property of the engine. -/
theorem Holds.whole (h : Holds p H a I ctx pl conds room st m) {P : Word → Prop}
    (inputs : ∀ x, I x → P x)
    (owned : ∀ r ∈ openWords pl.vm, Span P r.1 r.2)
    (still : ∀ r ∈ stillWords pl.vm, Span P r.1 r.2) : Span P pl.vm 440 := by
  refine ⟨h.engine.read.1, fun i lt => ?_⟩
  have part (o k : Nat) (span : Span P (pl.vm + word o) k) (low : o ≤ i) (high : i < o + k) :
      P (pl.vm + BitVec.ofNat 64 i) := by
    have := span.2 (i - o) (by omega)
    rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add, Nat.add_sub_cancel' low] at this
  have fixed (r : Word × Nat) (mem : r ∈ fixedWords pl.vm) : Span P r.1 r.2 :=
    (h.engine.fixed r mem).mono inputs
  by_cases i < 128
  · exact part 0 128 (by simpa [word] using fixed (pl.vm, 128) (by simp [fixedWords]))
      (by omega) (by omega)
  by_cases i < 168
  · exact part 128 40 (still (pl.vm + 128, 40) (by simp [stillWords])) (by omega) (by omega)
  by_cases i < 176
  · exact part 168 8 (owned (pl.vm + 168, 8) (by simp [openWords])) (by omega) (by omega)
  by_cases i < 288
  · exact part 176 112 (still (pl.vm + 176, 112) (by simp [stillWords])) (by omega) (by omega)
  by_cases i < 296
  · exact part 288 8 (fixed (pl.vm + 288, 8) (by simp [fixedWords])) (by omega) (by omega)
  by_cases i < 304
  · exact part 296 8 (owned (pl.vm + 296, 8) (by simp [openWords])) (by omega) (by omega)
  by_cases i < 328
  · exact part 304 24 (fixed (pl.vm + 304, 24) (by simp [fixedWords])) (by omega) (by omega)
  by_cases i < 336
  · exact part 328 8 (owned (pl.vm + 328, 8) (by simp [openWords])) (by omega) (by omega)
  by_cases i < 352
  · exact part 336 16 (fixed (pl.vm + 336, 16) (by simp [fixedWords])) (by omega) (by omega)
  by_cases i < 376
  · exact part 352 24 (owned (pl.vm + 352, 24) (by simp [openWords])) (by omega) (by omega)
  by_cases i < 384
  · exact part 376 8 (owned (pl.vm + 376, 8) (by simp [openWords])) (by omega) (by omega)
  by_cases i < 416
  · exact part 384 32 (still (pl.vm + 384, 32) (by simp [stillWords])) (by omega) (by omega)
  by_cases i < 424
  · exact part 416 8 (fixed (pl.vm + 416, 8) (by simp [fixedWords])) (by omega) (by omega)
  by_cases i < 432
  · exact part 424 8 (still (pl.vm + 424, 8) (by simp [stillWords])) (by omega) (by omega)
  exact part 432 8 (fixed (pl.vm + 432, 8) (by simp [fixedWords])) (by omega) (by omega)

/-- The fields of the witness program, the amount and the pointer to the record of the
script path are 48 bytes in a row. -/
theorem fields_whole {P : Word → Prop} {vm : Word} (fits : vm.toNat + 440 ≤ 2 ^ 64)
    (amount : Span P (vm + 416) 8)
    (still : ∀ r ∈ stillWords vm, ∀ i < r.2, P (r.1 + BitVec.ofNat 64 i)) :
    Span P (vm + 384) 48 := by
  refine ⟨?_, fun i lt => ?_⟩
  · rw [BitVec.toNat_add]
    exact (Nat.add_le_add_right (Nat.mod_le _ _) 48).trans (by
      change vm.toNat + 384 + 48 ≤ _
      omega)
  have part (o k : Nat) (all : ∀ i < k, P (vm + word o + BitVec.ofNat 64 i)) (low : o ≤ 384 + i)
      (high : 384 + i < o + k) : P (vm + 384 + BitVec.ofNat 64 i) := by
    have := all (384 + i - o) (by omega)
    rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add, Nat.add_sub_cancel' low, BitVec.ofNat_add,
      ← BitVec.add_assoc] at this
  by_cases i < 32
  · exact part 384 32 (still (vm + 384, 32) (by simp [stillWords])) (by omega) (by omega)
  by_cases i < 40
  · exact part 416 8 amount.2 (by omega) (by omega)
  exact part 424 8 (still (vm + 424, 8) (by simp [stillWords])) (by omega) (by omega)

/-- The amount is an input, and the loop owns the rest. -/
theorem Holds.fields (h : Holds p H a I ctx pl conds room st m) {P : Word → Prop}
    (inputs : ∀ x, I x → P x) (still : ∀ r ∈ stillWords pl.vm, Span P r.1 r.2) :
    Span P (pl.vm + 384) 48 :=
  fields_whole h.engine.read.1
    ((h.engine.fixed (pl.vm + 416, 8) (by simp [fixedWords])).mono inputs)
    fun r mem => (still r mem).2

/-- If the amount and the words that only the loop changes keep their bytes, then all
these fields do. -/
theorem fields_same {vm : Word} {out : Memory} (fits : vm.toNat + 440 ≤ 2 ^ 64)
    (amount : Span I (vm + 416) 8) (inputs : ∀ x, I x → out x = m x)
    (still : ∀ r ∈ stillWords vm, ∀ x, Hits r x → out x = m x) :
    ∀ x, Hits (vm + 384, 48) x → out x = m x := by
  have span := fields_whole (P := fun x => out x = m x) fits (amount.mono inputs) fun r mem i lt =>
    still r mem _ (hits_offset lt)
  intro x hit
  obtain ⟨i, lt, rfl⟩ := hit.offset
  exact span.2 i lt

/-- What holds for the inputs and for the words of the loop holds for the whole
engine. -/
theorem Holds.engine_span {P : Word → Prop} (h : Holds p H a I ctx pl conds room st m)
    (input : ∀ x, I x → P x) (own : ∀ o n, GoOwned p H a I o n m → Span P o n) :
    Span P pl.vm 440 :=
  h.whole input
    (fun r mem => own _ _ (h.owned r (List.mem_append_left _ (List.mem_append_left _ mem))))
    fun r mem => own _ _ (h.still r mem)

/-- No byte of the engine lies in the stack area. -/
theorem Holds.engine_off (h : Holds p H a I ctx pl conds room st m)
    (f : GoFrame p H a g I start m) : Span a.Off pl.vm 440 :=
  h.engine_span f.off fun _ _ own => own.off

/-- The bytes of the engine are in use. -/
theorem Holds.engine_live (h : Holds p H a I ctx pl conds room st m)
    (f : GoFrame p H a g I start m) : Span (H.live m) pl.vm 440 :=
  h.engine_span (fun x mem => (f.safe x mem).live) fun _ _ own => own.safe.mono fun _ s => s.live

end BtcLean.Impl.ISA.Loop
