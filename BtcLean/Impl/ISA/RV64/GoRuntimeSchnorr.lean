import BtcLean.Impl.ISA.RV64.ErrorCalls
import BtcLean.Impl.ISA.RV64.GoRuntimeCalls
import BtcLean.Impl.ISA.RV64.SchnorrCalls

/-!
  # One library meets the contracts of the BIP340 package on RV64

  Checked claims:
  * The library parses the key and the signature and gives the BIP340 verdict.
  * It converts the error of a Taproot signature.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {own : Library} {p : Permissions} {A : GoBump writerAssert} {s : State}
  {depth fee most : Nat} {x y : Word} {result : State → Prop} {rs : List (Word × Nat)}

private theorem reply (eq : plan A s = some (0, ret s x y 0 s.mem))
    (h : result (ret s x y 0 s.mem)) : Answers (library own p A) s result :=
  answer eq free kept_same h

private theorem nothing : GoEffect p writerAssert A.strict (s.regs 2) rs fee s.mem s.mem :=
  GoEffect.refl.weaken (Nat.zero_le _)

private theorem zero_bit (b : Bool) : bit (!b) = 0 ↔ b = true := by
  cases b <;> decide

private theorem low_bit (b : Bool) : bit b &&& 0xff = if b then 1 else 0 := by
  cases b <;> rfl

/-- The library serves the calls of the BIP340 package. -/
theorem schnorr : SchnorrCalls p (library own p A) A.strict depth most fee where
  key I start key s e slice _ _ _ := by
    refine reply (x := 0) (y := bit (!Schnorr.keyParses key)) ?_
      ⟨⟨rfl, rfl, rfl⟩, zero_bit _, nothing⟩
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 20 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, slice.bytes]
  sig I start sig s e slice _ _ := by
    refine reply (x := bit (!Schnorr.sigParses sig)) (y := 0) ?_
      ⟨⟨rfl, rfl, rfl⟩, zero_bit _, nothing⟩
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 21 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, slice.bytes]
  verify I start key sig hash s e keyAt sigAt hashAt _ _ _ _ _ := by
    refine reply (x := bit (Secp256k1.Schnorr.verify key hash sig)) (y := 0) ?_
      ⟨⟨rfl, rfl, rfl⟩, low_bit _, nothing⟩
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 22 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, keyAt.bytes, sigAt.bytes, hashAt.bytes]

/-- The library converts the error of a Taproot signature. -/
theorem raises (u : Usable p A) : ErrorCalls p (library own p A) A.strict depth := by
  intro I start s e _ _ _ _ _ room
  have high : A.floor ≤ (s.regs 2).toNat :=
    (Nat.le_add_right _ depth).trans e.frame.held.deep
  have least : 24 ≤ A.strict.room s.mem := room
  obtain ⟨-, -, -, -, -, -, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 16)]) u room
      fun i => s.mem (s.regs 11 + word i)
  exact answerTake u (plan_box e.pc high least) room ⟨⟨rfl, rfl, rfl⟩, effect⟩

end BtcLean.Impl.ISA.RV64.Runtime
