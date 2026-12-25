import BtcLean.Impl.ISA.LoopHolds

/-!
  # btcd's engine lies outside the stack area

  The words of the engine are inputs, words of the loop or cells of an opcode.
  This module does not depend on the architecture.

  Checked claims:
  * What holds for the inputs and for the owned words holds for the engine.
  * No byte of the engine lies in the stack area of the loop.
  * The engine is an object in use.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g conds : Word} {I : Word → Prop}
  {ctx : Script.Context} {pl : Place} {room : Nat} {st : Script.ExecState} {start m : Memory}

/-- What holds for the inputs and for the words of the loop holds for the whole
engine. -/
theorem Holds.engine_span {P : Word → Prop} (h : Holds p H a I ctx pl conds room st m)
    (input : ∀ x, I x → P x) (own : ∀ o n, GoOwned p H a I o n m → Span P o n) :
    Span P pl.vm 440 := by
  refine ⟨h.engine.read.1, fun i lt => ?_⟩
  have place {o n : Nat} (span : Span P (pl.vm + BitVec.ofNat 64 o) n) (le : o ≤ i)
      (lt' : i < o + n) : P (pl.vm + BitVec.ofNat 64 i) := by
    have := span.2 (i - o) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' le] at this
  have fixed (r : Word × Nat) (mem : r ∈ fixedWords pl.vm) : Span P r.1 r.2 :=
    (h.engine.fixed r mem).mono input
  have still (r : Word × Nat) (mem : r ∈ stillWords pl.vm) : Span P r.1 r.2 :=
    own _ _ (h.still r mem)
  have open_ (r : Word × Nat) (mem : r ∈ openWords pl.vm) : Span P r.1 r.2 :=
    own _ _ (h.owned r (List.mem_append_left _ (List.mem_append_left _ mem)))
  have first : Span P (pl.vm + BitVec.ofNat 64 0) 128 := by
    rw [show pl.vm + BitVec.ofNat 64 0 = pl.vm from BitVec.add_zero _]
    exact fixed (pl.vm, 128) (by simp [fixedWords])
  rcases Nat.lt_or_ge i 128 with a | a
  · exact place first (Nat.zero_le _) (by omega)
  rcases Nat.lt_or_ge i 168 with b | b
  · exact place (o := 128) (still (pl.vm + 128, 40) (by simp [stillWords])) a (by omega)
  rcases Nat.lt_or_ge i 176 with a | a
  · exact place (o := 168) (open_ (pl.vm + 168, 8) (by simp [openWords])) b (by omega)
  rcases Nat.lt_or_ge i 288 with b | b
  · exact place (o := 176) (still (pl.vm + 176, 112) (by simp [stillWords])) a (by omega)
  rcases Nat.lt_or_ge i 296 with a | a
  · exact place (o := 288) (fixed (pl.vm + 288, 8) (by simp [fixedWords])) b (by omega)
  rcases Nat.lt_or_ge i 304 with b | b
  · exact place (o := 296) (open_ (pl.vm + 296, 8) (by simp [openWords])) a (by omega)
  rcases Nat.lt_or_ge i 328 with a | a
  · exact place (o := 304) (fixed (pl.vm + 304, 24) (by simp [fixedWords])) b (by omega)
  rcases Nat.lt_or_ge i 336 with b | b
  · exact place (o := 328) (open_ (pl.vm + 328, 8) (by simp [openWords])) a (by omega)
  rcases Nat.lt_or_ge i 352 with a | a
  · exact place (o := 336) (fixed (pl.vm + 336, 16) (by simp [fixedWords])) b (by omega)
  rcases Nat.lt_or_ge i 376 with b | b
  · exact place (o := 352) (open_ (pl.vm + 352, 24) (by simp [openWords])) a (by omega)
  rcases Nat.lt_or_ge i 384 with a | a
  · exact place (o := 376) (open_ (pl.vm + 376, 8) (by simp [openWords])) b (by omega)
  rcases Nat.lt_or_ge i 432 with b | b
  · exact place (o := 384) (still (pl.vm + 384, 48) (by simp [stillWords])) a (by omega)
  · exact place (o := 432) (fixed (pl.vm + 432, 8) (by simp [fixedWords])) b (by omega)

/-- No byte of the engine lies in the stack area. -/
theorem Holds.engine_off (h : Holds p H a I ctx pl conds room st m)
    (f : GoFrame p H a g I start m) : Span a.Off pl.vm 440 :=
  h.engine_span f.off fun _ _ own => own.off

/-- The bytes of the engine are in use. -/
theorem Holds.engine_live (h : Holds p H a I ctx pl conds room st m)
    (f : GoFrame p H a g I start m) : Span (H.live m) pl.vm 440 :=
  h.engine_span (fun x mem => (f.safe x mem).live) fun _ _ own => own.safe.mono fun _ s => s.live

end BtcLean.Impl.ISA.Loop
