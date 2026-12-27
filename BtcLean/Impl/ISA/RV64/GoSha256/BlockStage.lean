import BtcLean.Impl.ISA.RV64.GoSha256.BlockChecks
import BtcLean.Impl.ISA.RV64.GoSha256.BlockReady

/-!
  # The memory of the loop in btcd's SHA-256 block function

  Checked claims:

  * the memory ranges of the checked run have their places and permissions for
    each block of a message
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.Reflect
open BtcLean.Impl.ISA.Core.Sha (chaining progress slice)
open Wide (Frozen)

/-- The addresses for block `i` and the chaining words before it. -/
structure Stage (P : Places) (m : Memory) (i : Nat) (A : Assignment) : Prop where
  /-- The stack pointer. -/
  low : A.base 1 = P.low
  /-- The address of the chaining words. -/
  state : A.base 2 = P.state
  /-- The address of the block. -/
  chunk : A.base 3 = P.chunk + BitVec.ofNat 64 (64 * i)
  /-- The end of the message. -/
  stop : A.base 4 = P.chunk + BitVec.ofNat 64 (64 * P.count)
  /-- The goroutine. -/
  routine : A.base 5 = P.routine
  /-- The chaining words. -/
  words : ∀ k < 8, A.free (1 + k) = (P.after m i)[k]!.toBitVec

variable {p : Permissions} {P : Places} {m heap : Memory} {i : Nat} {A : Assignment}

private theorem start_zero (a : Word) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a

/-- The ranges have their places and permissions. -/
theorem Stage.layout (stage : Stage P m i A) (ready : P.Ready p heap) (lt : i < P.count) :
    Layout A p blockShapes := by
  have frame : (Shape.mk 1 8 64 8 true).start A = P.low + 8#64 := by
    rw [Shape.start, stage.low]
  have state : (Shape.mk 2 0 32 8 true).start A = P.state := by
    rw [Shape.start, stage.state, start_zero]
  have chunk : (Shape.mk 3 0 64 1 false).start A = P.chunk + BitVec.ofNat 64 (64 * i) := by
    rw [Shape.start, stage.chunk, start_zero]
  have table : (Shape.mk 0 constantsBase 256 8 false).start A = constants.1 := by
    rw [Shape.start, A.origin]
    exact BitVec.zero_add _
  have part := P.block_part lt
  constructor
  · intro j s at_
    match j, at_ with
    | 0, at_ =>
      cases at_
      refine ⟨?_, fun _ => ?_, ?_⟩ <;> rw [frame]
      · exact ready.frame.read
      · exact ready.frame.write
      · exact ready.frame.aligned
    | 1, at_ =>
      cases at_
      refine ⟨?_, fun _ => ?_, ?_⟩ <;> rw [state]
      · exact ready.state.read
      · exact ready.state.write
      · exact ready.state.aligned
    | 2, at_ =>
      cases at_
      refine ⟨?_, (fun h => nomatch h), Nat.mod_one _⟩
      rw [chunk]
      exact ready.chunk.read.field (64 * i) 64 (by dsimp only; omega)
    | 3, at_ =>
      cases at_
      refine ⟨?_, (fun h => nomatch h), ?_⟩ <;> rw [table]
      · exact ready.data.table.read
      · exact ready.data.table.aligned
    | j + 4, at_ => simp [blockShapes] at at_
  · intro j k s r at_ at' ne writable
    have fixed {b : Word} {n : Nat} {u : Word × Nat} (own : Owned p.readable p.writable 8 (b, n))
        (h : Fixed p.writable u) : DisjointRead b n u.1 u.2 :=
      (apart_fixed h own.write .refl .refl).reads
    have block := ready.chunkFixed.part part
    match j, at_ with
    | 0, at_ =>
      cases at_
      rw [frame]
      match k, at' with
      | 0, _ => exact absurd rfl ne
      | 1, at' => cases at'; rw [state]; exact ready.apart.reads
      | 2, at' => cases at'; rw [chunk]; exact fixed ready.frame block
      | 3, at' => cases at'; rw [table]; exact fixed ready.frame ready.data.tableFixed
      | k + 4, at' => simp [blockShapes] at at'
    | 1, at_ =>
      cases at_
      rw [state]
      match k, at' with
      | 0, at' => cases at'; rw [frame]; exact ready.apart.symm.reads
      | 1, _ => exact absurd rfl ne
      | 2, at' => cases at'; rw [chunk]; exact fixed ready.state block
      | 3, at' => cases at'; rw [table]; exact fixed ready.state ready.data.tableFixed
      | k + 4, at' => simp [blockShapes] at at'
    | 2, at_ | 3, at_ =>
      cases at_
      contradiction
    | j + 4, at_ => simp [blockShapes] at at_

end BtcLean.Impl.ISA.RV64.GoSha256
