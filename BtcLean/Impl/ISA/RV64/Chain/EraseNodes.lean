import BtcLean.Impl.ISA.RV64.Chain.EraseFrame

/-!
  # The nodes that a deletion returns on RV64

  Checked claims:
  * `Since.both`: two steps that both return blocks.
  * `Dying.sub`, `Dying.rest`: the nodes that are left while a tree is deleted.
  * `Below.less`, `below_four`: the stack of a deletion. One call of the function handles
    nine levels of the tree, and the function needs at most 4544 bytes below the frame of
    its caller for a tree of height 35.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {m mid heap : Memory} {x sp : Word}
  {xs ys : List Word} {gone others T : List (Word × Nat)} {S : Word × Nat} {c d j k : Nat}

/-- A longer list of returned blocks. -/
theorem Since.more (h : Since H gone T c m heap) (all : ∀ b ∈ gone, b ∈ others) :
    Since H others T c m heap := by
  refine ⟨h.keeps.parts fun q mem => ?_, fun x own away => h.used x own fun q mem =>
    away q (all q mem), fun a k pos nonzero live ne =>
      h.blocks a k pos nonzero live fun b mem => ne b (all b mem), h.room⟩
  refine ⟨q, ?_, .refl⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact List.mem_append_left _ (all q mem)
  · exact List.mem_append_right _ mem

/-- Two steps that return blocks. -/
theorem Since.both (h : Since H gone T c m mid) (k : Since H others T d mid heap) :
    Since H (gone ++ others) T (c + d) m heap := by
  have one {x : Word} (away : Outside (gone ++ others) x) : Outside gone x := fun q mem =>
    away q (List.mem_append_left _ mem)
  have two {x : Word} (away : Outside (gone ++ others) x) : Outside others x := fun q mem =>
    away q (List.mem_append_right _ mem)
  refine ⟨fun x own gap => ?_, fun x own away => k.used x (h.used x own (one away)) (two away),
    fun a j pos nonzero live ne => k.blocks a j pos nonzero
      (h.blocks a j pos nonzero live fun b mem => ne b (List.mem_append_left _ mem))
      fun b mem => ne b (List.mem_append_right _ mem), fun j all => ?_⟩
  · have first := h.keeps x own fun q mem => gap q (by
      rcases List.mem_append.mp mem with mem | mem
      · exact List.mem_append_left _ (List.mem_append_left _ mem)
      · exact List.mem_append_right _ mem)
    have second := k.keeps x first.2 fun q mem => gap q (by
      rcases List.mem_append.mp mem with mem | mem
      · exact List.mem_append_left _ (List.mem_append_right _ mem)
      · exact List.mem_append_right _ mem)
    exact ⟨second.1.trans first.1, second.2⟩
  · refine k.room j (h.room _ ?_)
    rwa [Nat.add_assoc, Nat.add_comm d]

/-- The blocks of the nodes `xs`. -/
def nodes (xs : List Word) : List (Word × Nat) := xs.map fun x => (x, 72)

/-- The nodes `xs` are blocks in use. The deletion uses the range `S` as its stack. -/
structure Dying (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (xs : List Word)
    (m : Memory) : Prop where
  /-- The stack is in use. -/
  mine : H.Owned m S.1 S.2
  /-- No node is at address zero. -/
  nonzero : ∀ x ∈ xs, x ≠ 0#64
  /-- The program may use the nodes. -/
  own : ∀ x ∈ xs, Owned p.readable p.writable 8 (x, 72)
  /-- Each node is a block. -/
  live : ∀ x ∈ xs, H.block m x 72
  /-- The stack is apart from the nodes. -/
  clear : ∀ x ∈ xs, Apart S (x, 72)
  /-- The nodes are apart. -/
  apart : xs.Pairwise fun x y => Apart (x, 72) (y, 72)

/-- Some of the nodes. -/
theorem Dying.sub (h : Dying p H S xs m) (less : ys.Sublist xs) : Dying p H S ys m :=
  ⟨h.mine, fun x mem => h.nonzero x (less.subset mem), fun x mem => h.own x (less.subset mem),
    fun x mem => h.live x (less.subset mem), fun x mem => h.clear x (less.subset mem),
    h.apart.sublist less⟩

/-- A smaller stack. -/
theorem Dying.stack {S' : Word × Nat} (h : Dying p H S xs m) (part : Part S' S) :
    Dying p H S' xs m :=
  { h with mine := taken_part h.mine part, clear := fun x mem => (h.clear x mem).mono part }

/-- The other nodes keep their bytes when the nodes `ys` are returned. -/
theorem Dying.copy (h : Dying p H S (xs ++ ys) m) (step : Since H (nodes ys) [S] c m heap) :
    ∀ x ∈ xs, Copy m heap x x 72 := by
  obtain ⟨_, _, across⟩ := List.pairwise_append.mp h.apart
  intro x mem i lt
  refine step.keeps.byte (H.inside m x 72 (h.live x (List.mem_append_left _ mem))) ?_ lt
  intro q made
  rcases List.mem_append.mp made with made | made
  · obtain ⟨y, old, rfl⟩ := List.mem_map.mp made
    exact (across x mem y old).symm.reads
  · obtain rfl : q = S := by simpa using made
    exact (h.clear x (List.mem_append_left _ mem)).reads

/-- The other nodes stay when the nodes `ys` are returned. -/
theorem Dying.rest (h : Dying p H S (xs ++ ys) m) (step : Since H (nodes ys) [S] c m heap) :
    Dying p H S xs heap := by
  obtain ⟨_, _, across⟩ := List.pairwise_append.mp h.apart
  have sub := h.sub (List.sublist_append_left xs ys)
  refine { sub with mine := fun i lt => ?_, live := fun x mem => ?_ }
  · refine step.used _ (h.mine i lt) fun q made => ?_
    obtain ⟨y, old, rfl⟩ := List.mem_map.mp made
    exact Nat.not_lt.mp fun hit =>
      h.clear y (List.mem_append_right _ old) _ (hits_offset lt) hit
  · refine step.blocks x 72 (by decide) (sub.nonzero x mem) (sub.live x mem) fun q made same => ?_
    obtain ⟨y, old, rfl⟩ := List.mem_map.mp made
    dsimp only at same
    subst same
    exact across x mem x old _ (hits_offset (i := 0) (by decide)) (hits_offset (i := 0) (by decide))

/-- The stack `S` below `sp` has room for `k` nested calls of the function. -/
def Below (p : Permissions) : Nat → Word × Nat → Word → Prop
  | 0, S, sp => Owned p.readable p.writable 16 (sp - 4096#64, 4096) ∧ Part (sp - 4096#64, 4096) S
  | k + 1, S, sp => (Owned p.readable p.writable 16 (sp - 4096#64, 4096) ∧
      Part (sp - 4096#64, 4096) S) ∧ ∃ S', Part S' S ∧ Apart S' (sp - 112#64, 112) ∧
        Below p k S' (sp - 112#64)

/-- The part for the other functions. -/
theorem Below.here (h : Below p k S sp) : Owned p.readable p.writable 16 (sp - 4096#64, 4096) ∧
    Part (sp - 4096#64, 4096) S := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

/-- Fewer calls. -/
theorem Below.less (h : Below p k S sp) (le : j ≤ k) : Below p j S sp := by
  induction j generalizing k S sp with
  | zero => exact h.here
  | succ j ih =>
    obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    obtain ⟨here, S', part, gap, more⟩ := h
    exact ⟨here, S', part, gap, ih more (by omega)⟩

/-- The stack for four calls. -/
theorem below_four (own : Owned p.readable p.writable 16 (sp - 4544#64, 4544)) :
    Below p 4 (sp - 4544#64, 4544) sp := by
  have two : sp - 112#64 - 112#64 = sp - 224#64 := by rw [BitVec.sub_sub]; rfl
  have three : sp - 224#64 - 112#64 = sp - 336#64 := by rw [BitVec.sub_sub]; rfl
  have four : sp - 336#64 - 112#64 = sp - 448#64 := by rw [BitVec.sub_sub]; rfl
  refine ⟨⟨by region, by region⟩, (sp - 4544#64, 4432), by region, by region, ?_⟩
  refine ⟨⟨by region, by region⟩, (sp - 4544#64, 4320), by region, by region, ?_⟩
  rw [two]
  refine ⟨⟨by region, by region⟩, (sp - 4544#64, 4208), by region, by region, ?_⟩
  rw [three]
  refine ⟨⟨by region, by region⟩, (sp - 4544#64, 4096), by region, by region, ?_⟩
  rw [four]
  exact ⟨by region, by region⟩

end BtcLean.Impl.ISA.RV64.Chain
