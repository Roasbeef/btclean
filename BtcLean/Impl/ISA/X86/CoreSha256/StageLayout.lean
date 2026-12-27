import BtcLean.Impl.ISA.X86.CoreSha256.Checks
import BtcLean.Impl.ISA.X86.CoreSha256.Stage
import BtcLean.Impl.ISA.X86.Reflect.Pairs

/-!
  # The memory of the SHA-256 block function on x86-64

  Checked claims:

  * the memory ranges of the checked run have their places and permissions for
    each block of a call
  * the size of the message has no overflow
-/

namespace BtcLean.Impl.ISA.X86.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.X86.Reflect
open Wide (user Within)

variable {p : Permissions} {u : State} {A : Assignment} {i done : Nat} {m : Memory}

/-- Only the bytes that the call can change differ. -/
abbrev Kept (p : Permissions) (u : State) (m : Memory) : Prop :=
  Frozen (user (p.limit (Within (transformWrites u)))) u.mem m

private theorem frame_link (a : Word) : DisjointRead (a - 200) 200 a 8 := by
  intro j lt
  rw [show a + BitVec.ofNat 64 j - (a - 200) = BitVec.ofNat 64 (200 + j) by
    rw [BitVec.ofNat_add]
    generalize BitVec.ofNat 64 j = b
    bv_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The return address is not among the changed ranges. -/
theorem TransformCall.clear (call : TransformCall p u) :
    Clear (transformWrites u) (u.regs 4) 8 := by
  intro r mem
  simp only [transformWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact frame_link _
  · exact call.stateApart _ (.head _)

/-- The message is not among the changed ranges. -/
theorem TransformCall.clearChunk (call : TransformCall p u) :
    Clear (transformWrites u) (u.regs 6) (64 * (u.regs 2).toNat) := by
  intro r mem
  simp only [transformWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact call.frameApart _ (.tail _ (.head _))
  · exact call.stateApart _ (.tail _ (.head _))

/-- The ranges have their places and permissions. -/
theorem Stage.layout (stage : Stage u i done A) (call : TransformCall p u)
    (lt : i < (u.regs 2).toNat) :
    Layout A (user (p.limit (Within (transformWrites u)))) transformShapes := by
  have low := call.frameApart
  have high := call.stateApart
  have link := frame_link (u.regs 4)
  have bound : 64 * i + 64 ≤ 64 * (u.regs 2).toNat := by omega
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at low high
  have zero (a : Word) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  have frame : (Shape.mk 2 0 200 1 true).start A = u.regs 4 - 200 := by
    rw [Shape.start, stage.low, zero]
  have back : (Shape.mk 2 200 8 1 false).start A = u.regs 4 := by
    rw [Shape.start, stage.low]
    exact BitVec.sub_add_cancel _ _
  have state : (Shape.mk 3 0 32 1 true).start A = u.regs 7 := by
    rw [Shape.start, stage.state, zero]
  have chunk : (Shape.mk 4 0 64 1 false).start A = u.regs 6 + BitVec.ofNat 64 (64 * i) := by
    rw [Shape.start, stage.chunk, zero]
  have guards : (Shape.mk 1 0x28 8 1 false).start A = u.fsBase + 0x28 := by
    rw [Shape.start, stage.segment]
    rfl
  have one : (u.regs 4 - 200, 200) ∈ transformWrites u := .head _
  have two : (u.regs 7, 32) ∈ transformWrites u := .tail _ (.head _)
  apply layout_within
  · simp only [transformShapes, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true, frame, back, state, chunk, guards, one, two, true_and,
      true_implies, Bool.false_eq_true]
    exact ⟨call.frame, call.back.1, call.state, call.chunk.field _ _ bound, call.guard⟩
  · simp only [transformShapes, List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true, Separate, frame, back, state, chunk, guards,
      Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_eq_true, true_implies,
      List.Pairwise.nil]
    exact ⟨⟨link, low.1, low.2.1.field _ _ bound, low.2.2⟩, high.1.flip,
      high.2.1.field _ _ bound, high.2.2⟩

/-- The checked run applies to each block. -/
theorem Stage.fits (stage : Stage u i done A) (call : TransformCall p u)
    (lt : i < (u.regs 2).toNat) (kept : Kept p u m) :
    setting.Fits A (p.limit (Within (transformWrites u))) m :=
  ⟨table_ready, stage.layout call lt,
    loaded_frozen ⟨call.loaded.mapped, call.loaded.executable⟩ kept⟩

/-- The size of the message has no overflow. -/
theorem message_size (call : TransformCall p u) :
    (64 * u.regs 2).toNat = 64 * (u.regs 2).toNat := by
  have fit := call.chunk.1
  have apart := call.frameApart (u.regs 6, 64 * (u.regs 2).toNat) (by simp)
  have less : 64 * (u.regs 2).toNat < 2 ^ 64 := by
    rcases Nat.lt_or_ge (64 * (u.regs 2).toNat) (2 ^ 64) with lt | ge
    · exact lt
    · have size := (u.regs 4 - 200).isLt
      have zero : u.regs 6 = 0 := BitVec.eq_of_toNat_eq (by
        change _ = 0
        omega)
      have hit := apart (u.regs 4 - 200).toNat (Nat.lt_of_lt_of_le size ge)
      rw [zero, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hit
      change 200 ≤ ((0 : Word) + (u.regs 4 - 200) - (u.regs 4 - 200)).toNat at hit
      rw [BitVec.add_sub_cancel] at hit
      exact absurd hit (by decide)
  rw [BitVec.toNat_mul, show (64 : Word).toNat = 64 from rfl, Nat.mod_eq_of_lt less]

end BtcLean.Impl.ISA.X86.CoreSha256
