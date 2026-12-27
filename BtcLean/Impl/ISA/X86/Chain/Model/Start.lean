import BtcLean.Impl.ISA.RV64.Chain.Model.Start
import BtcLean.Impl.ISA.X86.Chain.Model.Program
import BtcLean.Impl.ISA.X86.Wide.Loaded

/-!
  # The first memory of the simple program on x86-64

  A run starts with the code, the constants and the inputs in memory. The
  heap is empty. The memory is built like the one of the
  [program for RV64](../../../RV64/Chain/Model/Start.lean). The stack is zero, so
  the return address is zero.

  Checked claims:
  * `start_world`: the runtime can serve calls from this memory.
  * `start_loaded`: the code is loaded.
  * `start_ready`: a function can start in this memory if its ranges lie in the
    frame of its caller or in the lower memory.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain.Model (Fit access first given guard)
open BtcLean.Impl.ISA.RV64.Go (World)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

variable {serve : Word → State → State} {parts : List (Word × Array (BitVec 8))}
  {i : CodeImage} {x : Word} {r : Nat → Word} {rs l : List (Word × Nat)} {depth cost : Nat}

/-- The runtime can serve calls. -/
theorem start_world (fit : Fit (Pinned.sizes parts)) (mem : guard ∈ parts) :
    World (program serve).base (given parts) (first parts) :=
  have world := RV64.Chain.Model.start_world (serve := fun _ t => t) fit mem
  { still := world.still
    live := world.live
    plain := world.plain
    off := world.off
    stack := world.stack
    guard := Low.shown (fun x hit => by
      have hit : (x - 0x0f000010#64).toNat < 8 := hit
      change x.toNat < 2 ^ 47
      bv_omega) world.guard
    guard_in := world.guard_in
    tidy := trivial }

/-- A function is loaded. -/
theorem start_loaded (fit : Fit (Pinned.sizes parts)) (mem : (i.base, i.bytes) ∈ parts)
    (text : i.base.toNat + i.bytes.size ≤ 0xa00000) : Loaded access i (first parts) := by
  refine ⟨(RV64.Chain.Model.start_constant fit mem).mapped, by omega, fun j lt => ?_⟩
  have at_ : (i.base + BitVec.ofNat 64 j).toNat < 0xa00000 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact ⟨at_.trans (by decide), at_⟩

/-- Memory above the ranges is zero. -/
theorem start_zero (fit : Fit (Pinned.sizes parts)) (high : 0x10000000 ≤ x.toNat) :
    first parts x = 0 := by
  refine Pinned.lookup_other (Bool.eq_false_iff.mpr fun own => ?_)
  obtain ⟨t, mem, at_⟩ := List.any_eq_true.mp own
  have at_ := of_decide_eq_true at_
  have := fit.2 _ (List.mem_map_of_mem mem)
  dsimp only at this
  omega

/-- A function can start. The ranges that it writes lie in the frame of its
caller, or in writable lower memory outside the constants and the inputs. The
ranges that it only reads lie in the lower memory. -/
theorem start_ready (fit : Fit (Pinned.sizes parts)) (mem : guard ∈ parts) (forward : Forward r)
    (zero : r 46 = 0#64 ∧ r 47 = 0#64) (thread : r 14 = 0x0f000000#64)
    (stack : 0x20000000 + depth ≤ (r 4).toNat ∧ (r 4).toNat + 8 ≤ 0x30000000 ∧
      (r 4).toNat % 8 = 0)
    (writes : ∀ s ∈ rs, ∀ x, Hits s x → (r 4).toNat + 8 ≤ x.toNat ∧ x.toNat < 0x30000000 ∨
      0x0f001000 ≤ x.toNat ∧ x.toNat < 0x10000000 ∧ ¬(given parts).I x)
    (reads : ∀ s ∈ l, s.1.toNat + s.2 ≤ 0x10000000) (apart : RV64.Go.Separate rs l)
    (room : cost ≤ 0x8000000) :
    Ready (program serve) (given parts) r (first parts) rs l depth cost := by
  have ready := RV64.Chain.Model.start_ready_of (serve := fun _ t => t)
    (r := fun k => if k = 2 then r 4 else if k = 27 then 0x0f000000#64 else 0#64) fit mem
    (show (0#64).toNat % 2 = 0 by decide) rfl (depth := depth)
    ⟨stack.1, le_trans (Nat.le_add_right _ _) stack.2.1, stack.2.2⟩
    (fun s mem x hit => (writes s mem x hit).imp_left fun ⟨low, high⟩ =>
      ⟨le_trans (Nat.le_add_right _ _) low, high⟩) reads apart room
  have none : readLE (first parts) (r 4) 8 = 0#64 := by
    refine (read_agree (heap := first parts) (m := fun _ => 0) fun x hit => ?_).trans ?_
    · have hit : (x - r 4).toNat < 8 := hit
      exact start_zero fit (by bv_omega)
    · simp [readLE]
  exact {
    link := by
      rw [none]
      change (0#64).toNat < 2 ^ 47
      decide
    high := stack.2.1
    clear := fun s mem x one two => by
      have one : (x - r 4).toNat < 8 := one
      rcases writes s mem x two with ⟨low, -⟩ | ⟨-, low, -⟩ <;> bv_omega
    forward := forward
    zero := zero
    thread := thread
    world := start_world fit mem
    stack := { ready.stack with }
    able := fun s mem x hit => by
      refine ⟨⟨?_, (ready.able s mem x hit).1⟩, (ready.able s mem x hit).2⟩
      change x.toNat < 2 ^ 47
      rcases writes s mem x hit with ⟨-, high⟩ | ⟨-, high, -⟩ <;> omega
    held := ready.held
    shown := ready.shown
    separate := apart
    room := ready.room }

end BtcLean.Impl.ISA.X86.Chain.Model
