import BtcLean.Impl.ISA.LoopHolds
import BtcLean.Impl.ISA.X86.LoopHeadless
import BtcLean.Impl.ISA.X86.ModelGround
import BtcLean.Impl.ISA.X86.ModelHash

/-!
  # The stack area of the example at the entry of btcd's script loop on x86-64

  The caller of Execute has its frame above the arena. The inputs of the loop are the memory
  below the arena, the witness above the stack, and some words of the engine. These facts
  hold for every engine that the example memory can have.

  Checked claims:
  * The stack area is free, and no input lies in it.
  * The words of the engine that hold no input belong to the loop.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {n depth : Nat} {a x : Word} {m low : Memory} {E : Nat → Word} {H : GoHeap}

/-- The inputs of the loop: the inputs of Execute, the witness above the stack, and the words
of the engine that never change. -/
def granted (x : Word) : Prop :=
  issued x ∨ 0x7e0000000000 ≤ x.toNat ∧ x.toNat < 0x800000000000 ∨
    0x4000000 ≤ x.toNat ∧ x.toNat < 0x4000080 ∨ 0x4000120 ≤ x.toNat ∧ x.toNat < 0x4000128 ∨
      0x4000130 ≤ x.toNat ∧ x.toNat < 0x4000148 ∨ 0x4000150 ≤ x.toNat ∧ x.toNat < 0x4000160 ∨
        0x40001a0 ≤ x.toNat ∧ x.toNat < 0x40001a8 ∨ 0x40001b0 ≤ x.toNat ∧ x.toNat < 0x40001b8

/-- The inputs outside the header of the main stack. The facts about the spend need no others. -/
def settled (x : Word) : Prop :=
  issued x ∨ 0x7e0000000000 ≤ x.toNat ∧ x.toNat < 0x800000000000 ∨
    0x4000000 ≤ x.toNat ∧ x.toNat < 0x4000080 ∨ 0x40001a0 ≤ x.toNat ∧ x.toNat < 0x40001a8

/-- They are inputs. -/
theorem settled_granted (h : settled x) : granted x := by
  unfold granted
  rcases h with h | h | h | h <;> simp [h]

/-- They are not in the header. -/
theorem settled_headless (h : settled x) : Loop.headless (spot 0) granted x := by
  refine ⟨settled_granted h, fun hit => ?_⟩
  rw [Hits, BitVec.toNat_sub, show (spot 0 + 288).toNat = 0x4000120 by decide] at hit
  have := x.isLt
  unfold settled issued at h
  omega

/-- The stack area of the loop. -/
def seat (depth : Nat) : StackArea := ⟨old + 144, depth, 152⟩

/-- An input lies below the free part of the arena, in the stack bound, or above the stack. -/
theorem granted_place (h : granted x) :
    ((x.toNat < 0x4000000 + 8 * 6070 ∨ 0x79fffffffff8 ≤ x.toNat ∧ x.toNat < 0x7a0000000000) ∨
      0x7e0000000000 ≤ x.toNat) ∧ ¬arena.Record x := by
  rcases h with old' | h
  · exact ⟨.inl (issued_low old'), issued_free old'⟩
  exact ⟨by omega, fun mine => by have := records mine; omega⟩

private theorem seat_nat (small : depth ≤ 2 ^ 40) :
    (old + 144 - word depth).toNat = 0x7d0000000090 - depth := by
  rw [BitVec.toNat_sub, show (old + 144).toNat = 0x7d0000000090 from by decide, word,
    BitVec.toNat_ofNat]
  omega

/-- An address in the arena, below it, or above the frame of the caller is not in the stack
area. -/
theorem seat_off (small : depth ≤ 2 ^ 40)
    (place : x.toNat < 0x7a0000000000 ∨ 0x7d0000000128 ≤ x.toNat) :
    (seat depth).Off x := by
  change depth + 152 ≤ (x - (old + 144 - word depth)).toNat
  rw [BitVec.toNat_sub, seat_nat small]
  omega

/-- What the runtime leaves alone: the part of the arena that is in use, what lies below it,
and what lies above the stack area. -/
theorem seat_kept (free : ¬arena.Record x)
    (place : (x.toNat < 0x4000000 + 8 * arena.used m ∨
      0x79fffffffff8 ≤ x.toNat ∧ x.toNat < 0x7a0000000000) ∨
      0x790000001000 ≤ x.toNat ∧ x.toNat < 0x790000001010 ∨ 0x7d0000000090 ≤ x.toNat) :
    arena.heap.Safe (old + 144) m x := by
  have few : arena.used m ≤ 0xf1fff800000 := Nat.min_le_left _ _
  refine ⟨?_, free, ?_⟩
  · change x.toNat < 0x4000000 + 8 * arena.used m ∨
      0x4000000 + 8 * 0xf1fff800000 + 0x1000 ≤ x.toNat
    omega
  change x.toNat < 0x7a0000000000 ∨ (old + 144).toNat ≤ x.toNat
  rw [show (old + 144).toNat = 0x7d0000000090 from by decide]
  omega

/-- What the runtime leaves alone while four objects are in use. -/
theorem seat_safe (used : 6070 ≤ arena.used m) (free : ¬arena.Record x)
    (place : (x.toNat < 0x4000000 + 8 * 6070 ∨
      0x79fffffffff8 ≤ x.toNat ∧ x.toNat < 0x7a0000000000) ∨ 0x7d0000000090 ≤ x.toNat) :
    arena.heap.Safe (old + 144) m x := seat_kept free (by omega)

/-- The stack area is free. -/
theorem seat_held (small : depth ≤ 2 ^ 40) :
    StackArea.Held permissions arena.heap (seat depth) := by
  have at_ := seat_nat small
  refine ⟨?_, interval ?_ fun x lo hi => ?_, interval ?_ fun x lo hi => ?_, fun x mine => ?_⟩
  · change 0x7a0000000000 + depth ≤ (old + 144).toNat
    rw [show (old + 144).toNat = 0x7d0000000090 from by decide]
    omega
  · change (old + 144 - word depth).toNat + (depth + 152) ≤ _
    omega
  · change (old + 144 - word depth).toNat ≤ _ at lo
    change _ < (old + 144 - word depth).toNat + (depth + 152) at hi
    rw [at_] at lo hi
    exact ⟨by omega, by omega⟩
  · change (old + 144 - word depth).toNat + (depth + 152) ≤ _
    omega
  · change (old + 144 - word depth).toNat ≤ _ at lo
    change _ < (old + 144 - word depth).toNat + (depth + 152) at hi
    rw [at_] at lo hi
    change 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47
    omega
  have := records mine
  exact seat_off small (.inl (by omega))

/-- The stack area, the goroutine and the inputs of the loop. -/
theorem seat_frame (guard : readLE low (thread + 16) 8 = stackLimit) (small : depth ≤ 2 ^ 40) :
    GoFrame permissions arena.heap (seat depth) thread granted
      (ground E low) (ground E low) where
  held := seat_held small
  aligned := (by decide : (old + 144).toNat % 8 = 0)
  used := by
    refine ⟨interval (show (old + 144).toNat + 152 ≤ 2 ^ 64 by decide) fun x lo hi =>
      seat_safe ground_used.ge (fun mine => ?_) (.inr lo), fun x lo _ => .inr ?_⟩
    · have := records mine
      have high : 0x7d0000000090 ≤ x.toNat := lo
      omega
    change 0x7a0000000000 ≤ x.toNat at lo
    change 0x4000000 + 8 * 0xf1fff800000 + 0x1000 ≤ x.toNat
    omega
  guard := ⟨by decide, guard_read.mono fun _ h => h.2,
    guard_held.mono fun _ h => .inl (issued_lasting h)⟩
  bound := by
    rw [(Spend.TxRead.Spans.keep (fun _ h => ground_same h) guard_held).trans guard]
    change 0x7a0000001000 + depth ≤ (old + 144).toNat
    rw [show (old + 144).toNat = 0x7d0000000090 from by decide]
    omega
  mark _ := by
    rw [(Spend.TxRead.Spans.keep (fun _ h => ground_same h) guard_held).trans guard]
    exact guard_mark
  off x mem := seat_off small ((granted_place mem).1.imp (by omega) (by omega))
  same _ _ := rfl
  safe x mem :=
    seat_safe ground_used.ge (granted_place mem).2 ((granted_place mem).1.imp_right (by omega))

/-- An object of the engine that holds no input. -/
theorem seat_owned (small : depth ≤ 2 ^ 40) (up : 0x4000000 ≤ a.toNat)
    (high : a.toNat + n ≤ 0x4000000 + 8 * 6070)
    (free : 0x4000080 ≤ a.toNat ∧ a.toNat + n ≤ 0x4000120 ∨
      0x4000128 ≤ a.toNat ∧ a.toNat + n ≤ 0x4000130 ∨
        0x4000148 ≤ a.toNat ∧ a.toNat + n ≤ 0x4000150 ∨
          0x4000160 ≤ a.toNat ∧ a.toNat + n ≤ 0x40001a0 ∨
            0x40001a8 ≤ a.toNat ∧ a.toNat + n ≤ 0x40001b0 ∨ 0x40001e8 ≤ a.toNat) :
    GoOwned permissions arena.heap (seat depth) granted a n
      (ground E low) where
  read := interval (by omega) fun x lo up =>
    show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega
  write := interval (by omega) fun x down up =>
    ⟨show 0x4000000 ≤ x.toNat by omega, show x.toNat < 2 ^ 47 by omega⟩
  safe := interval (by omega) fun x down up => seat_safe ground_used.ge (fun mine => by
    have := records mine
    omega) (.inl (.inl (by omega)))
  off := interval (by omega) fun x _ up => seat_off small (.inl (by omega))
  apart x mine := by
    unfold granted issued at mine
    rw [BitVec.toNat_sub]
    omega

/-- An array without elements holds no input. -/
theorem seat_none :
    GoOwned permissions arena.heap (seat depth) granted 0 0
      (ground E low) where
  read := interval (by decide) fun x _ up => absurd up (by simp)
  write := interval (by decide) fun x _ up => absurd up (by simp)
  safe := interval (by decide) fun x _ up => absurd up (by simp)
  off := interval (by decide) fun x _ up => absurd up (by simp)
  apart _ _ := Nat.zero_le _

/-- A range of inputs of the loop. -/
theorem seat_reach {I : Word → Prop} (fits : 0x1000 ≤ a.toNat ∧ a.toNat + n ≤ 2 ^ 47)
    (all : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → I x) :
    Span (Multisig.Seen permissions I) a n :=
  interval (by omega) fun x lo hi =>
    ⟨show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega, all x lo hi⟩

/-- Two ranges with a gap. -/
theorem seat_split {r q : Word × Nat}
    (one : r.1.toNat + r.2 ≤ q.1.toNat ∨ q.1.toNat + q.2 ≤ r.1.toNat)
    (low : r.1.toNat + r.2 < 2 ^ 64) (high : q.1.toNat + q.2 < 2 ^ 64) :
    BtcLean.Impl.ISA.Apart r q := by
  intro x hit other
  simp only [Hits, BitVec.toNat_sub] at hit other
  have := x.isLt
  omega

/-- A part of a word of the engine. -/
theorem ground_read {v r : Word} {o w : Nat} (at_ : E (o / 8) = v)
    (value : v >>> (8 * (o % 8)) &&& BitVec.ofNat 64 (2 ^ (8 * w) - 1) = r)
    (few : o + w ≤ 488) (one : o % 8 + w ≤ 8) :
    readLE (ground E low) (spot 0 + word o) w = r := by
  rw [ground_part few one, at_, value]

/-- What carries the facts about the arena over to another view of the heap. -/
structure Carried (H : GoHeap) (depth : Nat) (m : Memory) : Prop where
  /-- The frame of the loop. -/
  frame : GoFrame permissions arena.heap (seat depth) thread granted m m →
    GoFrame permissions H (seat depth) thread granted m m
  /-- The objects of the engine. -/
  owned : ∀ a n, GoOwned permissions arena.heap (seat depth) granted a n m →
    GoOwned permissions H (seat depth) granted a n m

end BtcLean.Impl.ISA.X86.Model
