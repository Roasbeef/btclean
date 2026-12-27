import BtcLean.Impl.ISA.LoopHolds
import BtcLean.Impl.ISA.RV64.ModelEngine

/-!
  # The stack of the example on RV64

  The caller of Execute has its frame above the arena. This module says which
  bytes the loop may use as its stack, and which bytes are its inputs.

  Checked claims:
  * The stack area is free, and no input lies in it.
  * The parts of the engine that hold no input belong to the loop.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {b : Board} {m : Memory} {n depth : Nat} {a x : Word}

/-- The stack pointer inside Execute. -/
def old : Word := 0xc0000000000000

/-- The stack area of the loop. The caller of the loop owns 136 bytes, which
also hold the arguments of NewEngine. -/
def seat (depth : Nat) : StackArea := ⟨old, depth, 136⟩

/-- The inputs of the loop: the scene, the list of scripts and the words of the
engine that never change. -/
def granted (x : Word) : Prop :=
  given x ∨ 0x40001b0 ≤ x.toNat ∧ x.toNat < 0x40001e8 ∨
    0x4000000 ≤ x.toNat ∧ x.toNat < 0x4000080 ∨ 0x4000120 ≤ x.toNat ∧ x.toNat < 0x4000128 ∨
      0x4000130 ≤ x.toNat ∧ x.toNat < 0x4000148 ∨ 0x4000150 ≤ x.toNat ∧ x.toNat < 0x4000160 ∨
        0x40001a0 ≤ x.toNat ∧ x.toNat < 0x40001a8

/-- An input lies below the free part of the arena, behind the gap, or above the stack. -/
theorem granted_place (h : granted x) :
    (x.toNat < 0x4000000 + 8 * 6070 ∨ 0x70000000001000 ≤ x.toNat ∧ x.toNat < 0x80000000000000 ∨
      0xe0000000000000 ≤ x.toNat) ∧ ¬arena.Record x := by
  rcases h with (low | high) | h
  · exact ⟨.inl (by omega), low.2⟩
  all_goals exact ⟨by omega, fun mine => by have := records mine; omega⟩

private theorem seat_nat (small : depth ≤ 2 ^ 40) :
    (old - word depth).toNat = 0xc0000000000000 - depth := by
  rw [BitVec.toNat_sub, show old.toNat = 0xc0000000000000 from rfl, word, BitVec.toNat_ofNat]
  omega

/-- An address in the arena, below it, right behind it, or above the stack is not in the
stack area. -/
theorem seat_off (small : depth ≤ 2 ^ 40)
    (place : x.toNat < 2 ^ 55 ∨ 0xc0000000000088 ≤ x.toNat) :
    (seat depth).Off x := by
  change depth + 136 ≤ (x - (old - word depth)).toNat
  rw [BitVec.toNat_sub, seat_nat small]
  omega

/-- What the runtime leaves alone while the objects of the engine are in use. -/
theorem seat_safe (used : arena.used m = 6070) (free : ¬arena.Record x)
    (place : x.toNat < 0x4000000 + 8 * 6070 ∨ 0x70000000001000 ≤ x.toNat ∧ x.toNat < 2 ^ 55 ∨
      0xc0000000000000 ≤ x.toNat) :
    arena.strict.Safe old m x := by
  refine ⟨?_, free, ?_⟩
  · change x.toNat < 0x4000000 + 8 * arena.used m ∨
      0x4000000 + 8 * (7 * 2 ^ 49 - 2 ^ 23) + 0x1000 ≤ x.toNat
    omega
  change x.toNat < 2 ^ 55 ∨ old.toNat ≤ x.toNat
  rw [show old.toNat = 0xc0000000000000 from rfl]
  omega

/-- The loop can read its inputs. -/
theorem granted_readable (h : granted x) : permissions.readable x := by
  rcases h with low | high
  · exact given_readable low
  exact readable_high (by omega)

/-- The stack area is free. -/
theorem seat_held (small : depth ≤ 2 ^ 40) :
    StackArea.Held permissions arena.strict (seat depth) := by
  have at_ := seat_nat small
  refine ⟨?_, interval ?_ fun x lo hi => ?_, readable_from ?_ ?_, fun x mine => ?_⟩
  · change 2 ^ 55 + depth ≤ old.toNat
    rw [show old.toNat = 0xc0000000000000 from rfl]
    omega
  · change (old - word depth).toNat + (depth + 136) ≤ _
    omega
  · change (old - word depth).toNat ≤ _ at lo
    change 0x4000000 ≤ x.toNat
    omega
  · change 0 < (old - word depth).toNat
    omega
  · change (old - word depth).toNat + (depth + 136) ≤ _
    omega
  have := records mine
  exact seat_off small (by omega)

/-- The stack area, the goroutine and the inputs of the loop. -/
theorem seat_frame (l : b.scene.Fits) (small : depth ≤ 2 ^ 40) :
    GoFrame permissions arena.strict (seat depth) thread granted b.memory b.memory where
  held := seat_held small
  aligned := (by decide : old.toNat % 8 = 0)
  used := by
    refine ⟨interval (show old.toNat + 136 ≤ 2 ^ 64 by decide) fun x lo hi =>
      seat_safe memory_used (fun mine => ?_) (.inr (.inr lo)), fun x lo _ => .inr ?_⟩
    · have := records mine
      have high : 0xc0000000000000 ≤ x.toNat := lo
      omega
    change 2 ^ 55 ≤ x.toNat at lo
    change 0x4000000 + 8 * (7 * 2 ^ 49 - 2 ^ 23) + 0x1000 ≤ x.toNat
    omega
  guard := ⟨by decide, readable_from (by decide) (by decide),
    guard_held.mono fun _ => .inl⟩
  bound := by
    rw [(Spend.TxRead.Spans.keep (P := given) (fun _ h => memory_same h) guard_held).trans
      (start_guard l)]
    change 0x80000000001000 + depth ≤ old.toNat
    rw [show old.toNat = 0xc0000000000000 from rfl]
    omega
  mark _ := by
    rw [(Spend.TxRead.Spans.keep (P := given) (fun _ h => memory_same h) guard_held).trans
      (start_guard l)]
    exact guard_mark
  off x mem := seat_off small (by have := (granted_place mem).1; omega)
  same _ _ := rfl
  safe x mem := seat_safe memory_used (granted_place mem).2
    ((granted_place mem).1.imp_right (by omega))

/-- An object of the engine that holds no input. -/
theorem seat_owned (small : depth ≤ 2 ^ 40) (low : 0x4000000 ≤ a.toNat)
    (high : a.toNat + n ≤ 0x4000000 + 8 * 6070)
    (free : 0x4000080 ≤ a.toNat ∧ a.toNat + n ≤ 0x4000120 ∨
      0x4000128 ≤ a.toNat ∧ a.toNat + n ≤ 0x4000130 ∨
        0x4000148 ≤ a.toNat ∧ a.toNat + n ≤ 0x4000150 ∨
          0x4000160 ≤ a.toNat ∧ a.toNat + n ≤ 0x40001a0 ∨
            0x40001a8 ≤ a.toNat ∧ a.toNat + n ≤ 0x40001b0 ∨ 0x40001e8 ≤ a.toNat) :
    GoOwned permissions arena.strict (seat depth) granted a n b.memory where
  read := readable_from (by omega) (by omega)
  write := interval (by omega) fun x down up => show 0x4000000 ≤ x.toNat by omega
  safe := interval (by omega) fun x down up => seat_safe memory_used (fun mine => by
    have := records mine
    omega) (.inl (by omega))
  off := interval (by omega) fun x _ up => seat_off small (.inl (by omega))
  apart x mine := by
    unfold granted given at mine
    have := x.isLt
    rw [BitVec.toNat_sub]
    omega

/-- An array without elements holds no input. -/
theorem none_owned :
    GoOwned permissions arena.strict (seat depth) granted 0 0 b.memory where
  read := interval (by decide) fun x _ up => absurd up (by simp)
  write := interval (by decide) fun x _ up => absurd up (by simp)
  safe := interval (by decide) fun x _ up => absurd up (by simp)
  off := interval (by decide) fun x _ up => absurd up (by simp)
  apart _ _ := Nat.zero_le _

/-- A range of inputs of the loop. -/
theorem reach (fits : a.toNat + n ≤ 2 ^ 64)
    (all : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → granted x) :
    Span (Seen permissions granted) a n :=
  interval fits fun x lo hi => ⟨granted_readable (all x lo hi), all x lo hi⟩

/-- Two ranges with a gap. -/
theorem split {r q : Word × Nat}
    (one : r.1.toNat + r.2 ≤ q.1.toNat ∨ q.1.toNat + q.2 ≤ r.1.toNat)
    (low : r.1.toNat + r.2 < 2 ^ 64) (high : q.1.toNat + q.2 < 2 ^ 64) :
    BtcLean.Impl.ISA.Apart r q := by
  intro x hit other
  simp only [Hits, BitVec.toNat_sub] at hit other
  have := x.isLt
  omega

end BtcLean.Impl.ISA.RV64.Model
