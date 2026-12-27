import BtcLean.Impl.ISA.RV64.CoreSha256.Checks
import BtcLean.Impl.ISA.RV64.CoreSha256.Stage

/-!
  # The memory of the SHA-256 block function

  Checked claims:

  * the memory ranges of the checked run have their places and permissions for
    each block of a call
  * the size of the message has no overflow
  * the message, the stack guard and its address keep their contents
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word State Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Reflect

variable {p : Permissions} {u : State} {cell guard : Word} {A : Assignment} {i done : Nat}
  {m : Memory}

/-- A part of a separate range is separate. -/
theorem part_apart {base a : Word} {size n off k : Nat} (h : DisjointRead base size a n)
    (inside : off + k ≤ n) : DisjointRead base size (a + BitVec.ofNat 64 off) k := by
  intro j lt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

private theorem inside_span {a : Word} {n : Nat} (small : n < 2 ^ 64) :
    ∀ j < n, (a + BitVec.ofNat 64 j - a).toNat < n := by
  intro j lt
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact lt

private theorem start_zero (a : Word) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a

/-- The ranges have their places and permissions. -/
theorem Stage.layout (stage : Stage u cell guard i done A) (call : TransformCall p u cell guard)
    (lt : i < (u.regs 12).toNat) : Layout A (p.limit (Changed u)) transformShapes := by
  have frame : (Shape.mk 1 0 640 8 true).start A = u.regs 2 - 640 := by
    rw [Shape.start, stage.low, start_zero]
  have state : (Shape.mk 2 0 32 8 true).start A = u.regs 10 := by
    rw [Shape.start, stage.state, start_zero]
  have chunk : (Shape.mk 3 0 64 1 false).start A = u.regs 11 + BitVec.ofNat 64 (64 * i) := by
    rw [Shape.start, stage.chunk, start_zero]
  have slot : (Shape.mk 0 0xd04a98 8 8 false).start A = 0xd04a98 := by
    rw [Shape.start, A.origin]
    rfl
  have guards : (Shape.mk 5 0 8 8 false).start A = cell := by
    rw [Shape.start, stage.cell, start_zero]
  have bound : 64 * i + 64 ≤ 64 * (u.regs 12).toNat := by omega
  constructor
  · intro j s at_
    match j, at_ with
    | 0, at_ =>
      cases at_
      refine ⟨by rw [frame]; exact call.frame.1, fun _ => ?_, ?_⟩
      · rw [frame]
        exact ⟨call.frame.2.1, fun j lt => ⟨call.frame.2.2 j lt,
          .inl (inside_span (by decide) j lt)⟩⟩
      · rw [frame]
        have top := call.top
        change (u.regs 2 - 640).toNat % 8 = 0
        rw [BitVec.toNat_sub, show (640 : Word).toNat = 640 from rfl]
        omega
    | 1, at_ =>
      cases at_
      refine ⟨by rw [state]; exact call.state.1, fun _ => ?_, by rw [state]; exact call.aligned⟩
      rw [state]
      exact ⟨call.state.2.1, fun j lt => ⟨call.state.2.2 j lt,
        .inr (inside_span (by decide) j lt)⟩⟩
    | 2, at_ =>
      cases at_
      exact ⟨by rw [chunk]; exact call.chunk.field _ _ bound, (fun h => nomatch h), Nat.mod_one _⟩
    | 3, at_ =>
      cases at_
      exact ⟨by rw [slot]; exact call.slot.1.2, (fun h => nomatch h), by rw [slot]; rfl⟩
    | 4, at_ =>
      cases at_
      exact ⟨by rw [guards]; exact call.guard.1.2, (fun h => nomatch h),
        by rw [guards]; exact call.guard.1.1⟩
    | j + 5, at_ => simp [transformShapes] at at_
  · intro j k s r at_ at' ne writable
    have low := call.frameApart
    have high := call.stateApart
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at low high
    match j, at_ with
    | 0, at_ =>
      cases at_
      rw [frame]
      match k, at' with
      | 0, _ => exact absurd rfl ne
      | 1, at' =>
        cases at'
        rw [state]
        exact low.1
      | 2, at' =>
        cases at'
        rw [chunk]
        exact part_apart low.2.1 bound
      | 3, at' =>
        cases at'
        rw [slot]
        exact low.2.2.1
      | 4, at' =>
        cases at'
        rw [guards]
        exact low.2.2.2
      | k + 5, at' => simp [transformShapes] at at'
    | 1, at_ =>
      cases at_
      rw [state]
      match k, at' with
      | 0, at' =>
        cases at'
        rw [frame]
        exact high.1
      | 1, _ => exact absurd rfl ne
      | 2, at' =>
        cases at'
        rw [chunk]
        exact part_apart high.2.1 bound
      | 3, at' =>
        cases at'
        rw [slot]
        exact high.2.2.1
      | 4, at' =>
        cases at'
        rw [guards]
        exact high.2.2.2
      | k + 5, at' => simp [transformShapes] at at'
    | 2, at_ | 3, at_ | 4, at_ =>
      cases at_
      contradiction
    | j + 5, at_ => simp [transformShapes] at at_

/-- The size of the message has no overflow. -/
theorem message_size (call : TransformCall p u cell guard) :
    (64 * u.regs 12).toNat = 64 * (u.regs 12).toNat := by
  have fit := call.chunk.1
  have apart := call.frameApart (u.regs 11, 64 * (u.regs 12).toNat) (by simp)
  have less : 64 * (u.regs 12).toNat < 2 ^ 64 := by
    rcases Nat.lt_or_ge (64 * (u.regs 12).toNat) (2 ^ 64) with lt | ge
    · exact lt
    · have size := (u.regs 2 - 640).isLt
      have zero : u.regs 11 = 0 := BitVec.eq_of_toNat_eq (by
        change _ = 0
        omega)
      have hit := apart (u.regs 2 - 640).toNat (Nat.lt_of_lt_of_le size ge)
      rw [zero, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hit
      change 640 ≤ ((0 : Word) + (u.regs 2 - 640) - (u.regs 2 - 640)).toNat at hit
      rw [BitVec.add_sub_cancel] at hit
      exact absurd hit (by decide)
  rw [BitVec.toNat_mul, show (64 : Word).toNat = 64 from rfl, Nat.mod_eq_of_lt less]
/-- A range apart from the changed bytes keeps its contents. -/
theorem kept_read {a : Word} {n : Nat}
    (frame : ∀ x, ¬(p.limit (Changed u)).writable x → m x = u.mem x)
    (low : DisjointRead (u.regs 2 - 640) 640 a n) (high : DisjointRead (u.regs 10) 32 a n) :
    readLE m a n = readLE u.mem a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun j lt => low j (by omega)) fun j lt => high j (by omega), frame]
    rintro ⟨_, in_ | in_⟩
    · exact absurd in_ (Nat.not_lt.mpr (low n (Nat.lt_succ_self n)))
    · exact absurd in_ (Nat.not_lt.mpr (high n (Nat.lt_succ_self n)))

end BtcLean.Impl.ISA.RV64.CoreSha256
