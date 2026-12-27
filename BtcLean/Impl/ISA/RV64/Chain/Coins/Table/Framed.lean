import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.Setting
import BtcLean.Impl.ISA.RV64.Chain.OneRange

/-!
# The frame of a function of a coin cache

The functions of the table have the same form of frame. It holds the caller's registers and the
value of the stack guard. The lists of the saved and of the unused registers tell the frames of
two functions apart.

Checked claims:

* `Framed.after`: the frame survives a step that leaves its bytes alone.
* `Framed.wider`: a bound for more changes and a higher cost.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- Register `q.2` of the caller is `q.1` bytes below the caller's stack pointer. -/
def SavedAt (r : Nat → Word) (heap : Memory) : List (Nat × Nat) → Prop
  | [] => True
  | q :: rest => readLE heap (r 2 - BitVec.ofNat 64 q.1) 8 = r q.2 ∧ SavedAt r heap rest

/-- The frame of `depth` bytes. The function and the functions that it calls use `total` bytes of
stack. `S` are the other ranges that may have changed, and `c` is the cost so far. -/
structure Framed (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (depth total guard : Nat) (saves : List (Nat × Nat)) (same : List Nat)
    (S : List (Word × Nat)) (c : Nat) (r u : Nat → Word) (m heap : Memory) : Prop where
  /-- The setting of the program. -/
  setting : CoinSetting p lib H cell heap
  /-- The stack pointer. -/
  top : u 2 = r 2 - BitVec.ofNat 64 depth
  /-- The registers that the function does not use. -/
  kept : Keeps same u r
  /-- The saved registers. -/
  saved : SavedAt r heap saves
  /-- The guard. -/
  guarded : readLE heap (r 2 - BitVec.ofNat 64 guard) 8 = readLE heap cell 8
  /-- Only the stack and the ranges `S` have changed. -/
  since : Since H [] ((r 2 - BitVec.ofNat 64 total, total) :: S) c m heap

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell : Word}
  {depth total guard : Nat} {saves : List (Nat × Nat)} {same : List Nat}
  {S S' T : List (Word × Nat)} {c d : Nat} {r u w : Nat → Word} {m heap out : Memory}

/-- A word of a frame. -/
theorem frame_word {o : Nat} (copy : Copy heap out (r 2 - BitVec.ofNat 64 depth)
    (r 2 - BitVec.ofNat 64 depth) depth) (low : 8 ≤ o) (high : o ≤ depth) :
    readLE out (r 2 - BitVec.ofNat 64 o) 8 = readLE heap (r 2 - BitVec.ofNat 64 o) 8 := by
  have eq : r 2 - BitVec.ofNat 64 depth + BitVec.ofNat 64 (depth - o) =
      r 2 - BitVec.ofNat 64 o := by
    have sum : BitVec.ofNat 64 depth = BitVec.ofNat 64 (depth - o) + BitVec.ofNat 64 o := by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel high]
    rw [sum]
    generalize BitVec.ofNat 64 (depth - o) = x
    generalize BitVec.ofNat 64 o = y
    bv_omega
  have := read_copied (copy_slice copy (o := depth - o) (k := 8) (by omega))
  rwa [eq] at this

/-- The saved registers survive a step that keeps the bytes of the frame. -/
theorem SavedAt.copied (h : SavedAt r heap saves)
    (copy : Copy heap out (r 2 - BitVec.ofNat 64 depth) (r 2 - BitVec.ofNat 64 depth) depth)
    (fit : ∀ q ∈ saves, 8 ≤ q.1 ∧ q.1 ≤ depth) :
    SavedAt r out saves := by
  induction saves with
  | nil => trivial
  | cons q saves ih =>
    have here := fit q (.head _)
    exact ⟨(frame_word copy here.1 here.2).trans h.1, ih h.2 fun q mem => fit q (.tail _ mem)⟩

/-- The frame lies in the stack of the function. -/
theorem frame_part (deep : depth ≤ total) (_ : total < 2 ^ 64) :
    Part (r 2 - BitVec.ofNat 64 depth, depth) (r 2 - BitVec.ofNat 64 total, total) := by
  have eq : r 2 - BitVec.ofNat 64 depth =
      r 2 - BitVec.ofNat 64 total + BitVec.ofNat 64 (total - depth) := by
    have sum : BitVec.ofNat 64 total = BitVec.ofNat 64 (total - depth) + BitVec.ofNat 64 depth := by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel deep]
    rw [sum]
    generalize BitVec.ofNat 64 (total - depth) = x
    generalize BitVec.ofNat 64 depth = y
    bv_omega
  rw [eq]
  exact part_slice (by omega)

/-- The frame after a step that leaves it alone. -/
theorem Framed.after (h : Framed p lib H cell depth total guard saves same S c r u m heap)
    (stack : H.Owned m (r 2 - BitVec.ofNat 64 total) total) (still : Frozen p heap out)
    (step : Since H [] T d heap out)
    (off : ∀ q ∈ T, Apart q (r 2 - BitVec.ofNat 64 depth, depth))
    (inside : ∀ q ∈ T, (∃ c ∈ (r 2 - BitVec.ofNat 64 total, total) :: S, Part q c) ∨
      Unused H m q)
    (top : w 2 = u 2) (kept : Keeps same w u)
    (fit : (∀ q ∈ (guard, 0) :: saves, 8 ≤ q.1 ∧ q.1 ≤ depth) ∧ depth ≤ total ∧ total < 2 ^ 64 :=
      by decide) :
    Framed p lib H cell depth total guard saves same S (c + d) r w m out := by
  obtain ⟨setting, u2, keep, saved, guarded, since⟩ := h
  have own : H.Owned heap (r 2 - BitVec.ofNat 64 depth) depth :=
    since.owned (taken_part stack (frame_part fit.2.1 fit.2.2))
  have copy := step.copy own off
  have here := fit.1 _ (.head _)
  refine ⟨setting.frozen still, top.trans u2, fun i mem => (kept i mem).trans (keep i mem),
    saved.copied copy fun q mem => fit.1 q (.tail _ mem), ?_, since.trans step (by simp) inside⟩
  rw [frame_word copy here.1 here.2, guarded]
  exact (read_copied (fixed_copy still setting.host.guardFixed)).symm

/-- A bound for more changes and a higher cost. -/
theorem Framed.wider (h : Framed p lib H cell depth total guard saves same S c r u m heap)
    (le : c ≤ d) (more : ∀ q ∈ S, ∃ c ∈ S', Part q c) :
    Framed p lib H cell depth total guard saves same S' d r u m heap :=
  { h with since := (h.since.less le).parts (List.forall_mem_cons.mpr
      ⟨⟨_, .head _, .refl⟩, fun q mem => (more q mem).imp fun _ ⟨inside, part⟩ =>
        ⟨.tail _ inside, part⟩⟩) }

end BtcLean.Impl.ISA.RV64.Chain
