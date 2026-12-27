import BtcLean.Impl.ISA.RV64.LeafModelMemory
import BtcLean.Impl.ISA.RV64.ModelStack

/-!
  # The stack and the inputs of the script path example on RV64

  Checked claims:
  * The stack area and the inputs meet the assumptions about a frame.
  * The loop owns every object of the arena that holds no input.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The inputs of the leaf script: the scene, the table of spent outputs, the
list of scripts, the words of the engine that never change, and the record of
the script path without its two counters. -/
def leafGranted (x : Word) : Prop :=
  given x ∨ 0x70000000001000 ≤ x.toNat ∧ x.toNat < 0x80000000000000 ∨
    0x4000000 ≤ x.toNat ∧ x.toNat < 0x4000080 ∨ 0x4000120 ≤ x.toNat ∧ x.toNat < 0x4000128 ∨
      0x4000130 ≤ x.toNat ∧ x.toNat < 0x4000148 ∨ 0x4000150 ≤ x.toNat ∧ x.toNat < 0x4000160 ∨
        0x40001a0 ≤ x.toNat ∧ x.toNat < 0x40001a8 ∨ 0x40001b0 ≤ x.toNat ∧ x.toNat < 0x40001b8 ∨
          0x400bdb0 ≤ x.toNat ∧ x.toNat < 0x400be10 ∨ 0x400be14 ≤ x.toNat ∧ x.toNat < 0x400be34 ∨
            0x400be38 ≤ x.toNat ∧ x.toNat < 0x400be40

variable {P : Path} {a x : Word} {n depth : Nat}

/-- An input lies in the used part of the arena, below it, in the free memory
between the arena and the stack, or above the stack. -/
theorem leaf_place (h : leafGranted x) : (x.toNat < 0x400be40 ∨
    0x70000000001000 ≤ x.toNat ∧ x.toNat < 0x80000000000000 ∨ 0xe0000000000000 ≤ x.toNat) ∧
      ¬arena.Record x := by
  rcases h with (low | high) | h
  · exact ⟨.inl (by omega), low.2⟩
  all_goals exact ⟨by omega, fun mine => by have := records mine; omega⟩

/-- The loop can read its inputs. -/
theorem leaf_readable (h : leafGranted x) : permissions.readable x :=
  readable_pos (by unfold leafGranted given at h; omega)

/-- An address in one of these places is not in the stack area. -/
theorem leaf_off (small : depth ≤ 2 ^ 40) (place : x.toNat < 0x400be40 ∨
    0x70000000001000 ≤ x.toNat ∧ x.toNat < 0x80000000000000 ∨ 0xc0000000000088 ≤ x.toNat) :
    (seat depth).Off x := by
  change depth + 136 ≤ (x - (old - word depth)).toNat
  rw [BitVec.toNat_sub, show (old - word depth).toNat = 0xc0000000000000 - depth by
    rw [BitVec.toNat_sub, show old.toNat = 0xc0000000000000 from rfl, word, BitVec.toNat_ofNat]
    omega]
  omega

/-- What the runtime leaves alone while the objects of the engine are in use. -/
theorem leaf_safe (free : ¬arena.Record x) (place : x.toNat < 0x400be40 ∨
    0x70000000001000 ≤ x.toNat ∧ x.toNat < 0x80000000000000 ∨ 0xc0000000000000 ≤ x.toNat) :
    arena.strict.Safe old P.memory x := by
  refine ⟨?_, free, ?_⟩
  · change x.toNat < 0x4000000 + 8 * arena.used P.memory ∨
      0x4000000 + 8 * (7 * 2 ^ 49 - 2 ^ 23) + 0x1000 ≤ x.toNat
    rw [leaf_used]
    omega
  change x.toNat < 2 ^ 55 ∨ old.toNat ≤ x.toNat
  rw [show old.toNat = 0xc0000000000000 from rfl]
  omega

/-- The stack area, the goroutine and the inputs. -/
theorem leaf_frame (l : P.Fits) (small : depth ≤ 2 ^ 40) :
    GoFrame permissions arena.strict (seat depth) thread leafGranted P.memory P.memory where
  held := seat_held small
  aligned := (by decide : old.toNat % 8 = 0)
  used := by
    refine ⟨interval (show old.toNat + 136 ≤ 2 ^ 64 by decide) fun x lo hi =>
      leaf_safe (fun mine => ?_) (.inr (.inr lo)), fun x lo _ => .inr ?_⟩
    · have := records mine
      have high : 0xc0000000000000 ≤ x.toNat := lo
      omega
    change 2 ^ 55 ≤ x.toNat at lo
    change 0x4000000 + 8 * (7 * 2 ^ 49 - 2 ^ 23) + 0x1000 ≤ x.toNat
    omega
  guard := ⟨by decide, readable_from (by decide) (by decide),
    guard_held.mono fun _ => .inl⟩
  bound := by
    rw [(Spend.TxRead.Spans.keep (P := given) (fun _ h => leaf_same l h) guard_held).trans
      (start_guard l.scene)]
    change 0x80000000001000 + depth ≤ old.toNat
    rw [show old.toNat = 0xc0000000000000 from rfl]
    omega
  mark _ := by
    rw [(Spend.TxRead.Spans.keep (P := given) (fun _ h => leaf_same l h) guard_held).trans
      (start_guard l.scene)]
    exact guard_mark
  off x mem := leaf_off small (by have := (leaf_place mem).1; omega)
  same _ _ := rfl
  safe x mem := leaf_safe (leaf_place mem).2 (by have := (leaf_place mem).1; omega)

/-- An object of the arena that holds no input. -/
theorem leaf_owned (small : depth ≤ 2 ^ 40) (low : 0x4000080 ≤ a.toNat)
    (high : a.toNat + n ≤ 0x400be38)
    (free : a.toNat + n ≤ 0x4000120 ∨ 0x4000128 ≤ a.toNat ∧ a.toNat + n ≤ 0x4000130 ∨
      0x4000148 ≤ a.toNat ∧ a.toNat + n ≤ 0x4000150 ∨
        0x4000160 ≤ a.toNat ∧ a.toNat + n ≤ 0x40001a0 ∨
          0x40001a8 ≤ a.toNat ∧ a.toNat + n ≤ 0x40001b0 ∨
            0x40001b8 ≤ a.toNat ∧ a.toNat + n ≤ 0x400bdb0 ∨
              0x400be10 ≤ a.toNat ∧ a.toNat + n ≤ 0x400be14 ∨ 0x400be34 ≤ a.toNat) :
    GoOwned permissions arena.strict (seat depth) leafGranted a n P.memory where
  read := readable_from (by omega) (by omega)
  write := interval (by omega) fun x down up => show 0x4000000 ≤ x.toNat by omega
  safe := interval (by omega) fun x down up => leaf_safe (fun mine => by
    have := records mine
    omega) (.inl (by omega))
  off := interval (by omega) fun x _ up => leaf_off small (.inl (by omega))
  apart x mine := by
    unfold leafGranted given at mine
    have := x.isLt
    rw [BitVec.toNat_sub]
    omega

/-- An array without elements holds no input. -/
theorem leaf_empty :
    GoOwned permissions arena.strict (seat depth) leafGranted 0 0 P.memory where
  read := interval (by decide) fun x _ up => absurd up (by simp)
  write := interval (by decide) fun x _ up => absurd up (by simp)
  safe := interval (by decide) fun x _ up => absurd up (by simp)
  off := interval (by decide) fun x _ up => absurd up (by simp)
  apart _ _ := Nat.zero_le _

/-- A range of inputs. -/
theorem leaf_reach (fits : a.toNat + n ≤ 2 ^ 64)
    (all : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → leafGranted x) :
    Span (Seen permissions leafGranted) a n :=
  interval fits fun x lo hi => ⟨leaf_readable (all x lo hi), all x lo hi⟩

end BtcLean.Impl.ISA.RV64.Model
