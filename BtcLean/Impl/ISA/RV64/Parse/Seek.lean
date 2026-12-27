import BtcLean.Impl.ISA.RV64.Parse.HashEnv

/-!
  # The search for witness data in Core on RV64

  `CTransaction::ComputeHasWitness` looks at four inputs in each round.

  Checked claims:
  * `Seek.leave`: the end of the function.
  * `Seek.told`, `Seek.found`: the function returns true at an input with witness data.
  * `Probe.of`: a witness stack answers the question.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

/-- The function during the search. The inputs end at `last`, and register 15 holds the
place `c`. -/
structure Seek (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (m : Memory)
    (last c : Word) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The code and the constants. -/
  env : HashEnv p lib cell heap
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 32#64, 32)
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 32#64
  /-- The end of the inputs. -/
  u11 : u 11 = last
  /-- The current input. -/
  u15 : u 15 = c
  /-- The address of the guard. -/
  u16 : u 16 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 24#64) 8 = readLE heap cell 8
  /-- Only the stack changes. -/
  changes : Changes [(r 2 - 32#64, 32)] m heap

/-- The input at `a` has an empty witness stack exactly if `empty` is true. -/
def Probe (p : Permissions) (a : Word) (empty : Bool) (heap : Memory) : Prop :=
  Given p 8 (a + 80#64, 16) ∧
    (readLE heap (a + 80#64) 8 = readLE heap (a + 88#64) 8 ↔ empty = true)

variable {p : Permissions} {lib : Library} {cell last c a : Word} {m heap : Memory}
  {r u : Nat → Word} {n : Nat} {e : Bool}

/-- The answer survives changes of writable bytes. -/
theorem Probe.frozen {out : Memory} (h : Probe p a e heap) (keep : Frozen p heap out) :
    Probe p a e out := by
  refine ⟨h.1, ?_⟩
  have second : readLE out (a + 80#64 + 8#64) 8 = readLE heap (a + 80#64 + 8#64) 8 :=
    h.1.field keep 8 8 (by decide)
  rw [show a + 80#64 + 8#64 = a + 88#64 from BitVec.add_assoc ..] at second
  rw [h.1.first keep 8 (by decide), second]
  exact h.2

/-- Such answers survive changes of writable bytes. -/
instance steadyProbe : Fact (Steady p (Probe p)) := ⟨Probe.frozen⟩

/-- The function returns the number `v`. -/
abbrev Sought (r : Nat → Word) (m : Memory) (v : Word) : State → Prop :=
  Returned ⟨coreRV64HasWitnessBase, r, m⟩ [(r 2 - 32#64, 32)] fun q _ => q 10 = v

/-- The end of the function. -/
theorem Seek.leave (s : Seek p lib cell r m last c u heap) {v : Word} (u10 : u 10 = v) :
    Leads p lib ⟨coreRV64HasWitnessBase + 120#64, u, heap⟩ (Sought r m v) := by
  have ⟨env, link, stack, u2, u11, u15, u16, kept, s1, sg, changes⟩ := s
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, _, _, _⟩ := env.host
  have code' := env.code .hasWitness
  rv_run code'
  rv_run code'
  rv_return

/-- In front of the end some bytes are left. -/
theorem some_left (before : c ≠ last) : 0 < (last - c).toNat := by
  have := BitVec.toNat_ne.mp before
  have := c.isLt
  have := last.isLt
  rw [BitVec.toNat_sub]
  omega

/-- The function returns true if some bytes are left. -/
theorem Seek.told (s : Seek p lib cell r m last c u heap) (before : c ≠ last)
    (u14 : u 14 = last - c) :
    Leads p lib ⟨coreRV64HasWitnessBase + 116#64, u, heap⟩ (Sought r m 1#64) := by
  have ⟨env, link, stack, u2, u11, u15, u16, kept, s1, sg, changes⟩ := s
  have code' := env.code .hasWitness
  rv_run code' 120
  rw [ite_eq_left (some_left before)]
  refine Seek.leave (last := last) (c := c) ⟨env, link, stack, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_keeps, s1, sg, changes⟩ (by rv_fact)

/-- The function returns true at an input with witness data. -/
theorem Seek.found (s : Seek p lib cell r m last c u heap) (before : c ≠ last) :
    Leads p lib ⟨coreRV64HasWitnessBase + 112#64, u, heap⟩ (Sought r m 1#64) := by
  have ⟨env, link, stack, u2, u11, u15, u16, kept, s1, sg, changes⟩ := s
  have code' := env.code .hasWitness
  rv_run code' 116
  exact Seek.told (last := last) (c := c) ⟨env, link, stack, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_keeps, s1, sg, changes⟩ before (by rv_fact)

/-- A witness stack answers the question. -/
theorem Probe.of {stack : List (List UInt8)} (row : StackAt p (a + 80#64) stack heap) :
    Probe p a stack.isEmpty heap := by
  obtain ⟨⟨shown, fixed⟩, b, first, second, room, _⟩ := row
  refine ⟨⟨⟨shown.aligned, Nat.le_trans (Nat.add_le_add_left (by decide : 16 ≤ 24) _) shown.read.1,
    fun i lt => shown.read.2 i (Nat.lt_trans lt (by decide : 16 < 24))⟩,
    fun x hit => fixed x (Nat.lt_trans hit (by decide : 16 < 24))⟩, ?_⟩
  rw [show a + 80#64 + 8#64 = a + 88#64 from BitVec.add_assoc ..] at second
  rw [first, second]
  cases stack with
  | nil => simp
  | cons x xs => exact iff_of_false (some_rows (by decide) room).symm Bool.false_ne_true

end BtcLean.Impl.ISA.RV64.Parse
