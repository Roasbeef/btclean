import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxCursor

/-!
  # Removing scalar padding on RV64

  Checked claims:
  * Every leading zero advances the selected field only, including all-zero contents.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 2048

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

open Core.SecpParse (shortContent compactField)
open BtcLean.Impl.ISA.TokenizerImages
open Short (Args)
variable {old : Nat → Word} {upper : Bool} {ptr stop : Word}

/-- A zero of the second scalar advances x22 without losing the stored
marker. The last such byte takes the zero-count copy branch. -/
theorem upperStep (image : Linked m) (atByte : Cursor true r old q ptr (n + 1))
    (lt : n < 520) (access : DataAccess permissions.readable ptr 1)
    (zero : readLE m ptr 1 = 0) :
    ∃ next, CheckedTrace permissions ⟨scalarSite true (n + 1), q, m⟩
      ⟨scalarSite true n, next, m⟩ ∧ Cursor true r old next (ptr + 1) n := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨held, src, len, kept⟩ := atByte
  change q 9 + q 22 = ptr at src
  change q 23 = _ at len
  have sub : word (n + 1) + -1 = word n := by
    rw [← offset]
    exact add_neg_cancel_right _ _
  suffices h : CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 332, q, m⟩
      (fun t => t.pc = scalarSite true n ∧ Cursor true r old t.regs (ptr + 1) n ∧ t.mem = m) by
    obtain ⟨⟨_, regs, _⟩, path, rfl, next, rfl⟩ := h
    exact ⟨regs, path, next⟩
  rv_window mapped ex
  rw [src, zero]
  refine ⟨access, ?_⟩
  rw [ite_eq_left (by decide)]
  rv_window mapped ex
  rw [len, sub]
  refine ⟨_, .refl, ?_, ⟨held, ?_, rfl, kept⟩, rfl⟩
  · by_cases empty : n = 0
    · subst n
      rfl
    rw [ite_eq_right (mt beq_iff_eq.mp (nonzero (by omega) (by omega)))]
    simp [scalarSite, empty]
  change q 9 + (q 22 + 1) = _
  rw [← BitVec.add_assoc, src]

/-- Both loops consume the whole measured leading-zero prefix,
preserving the remaining count even when it becomes zero. -/
theorem scan (image : Linked m) (atByte : Cursor upper r old q ptr (k + xs.length))
    (fit : k + xs.length ≤ 520)
    (range : Core.ScriptRange m ptr stop (shortContent xs k))
    (lo : 0x4000000 ≤ ptr.toNat) (hi : stop.toNat ≤ 0x90000000) :
    ∃ next, CheckedTrace permissions ⟨scalarSite upper (k + xs.length), q, m⟩
      ⟨scalarSite upper xs.length, next, m⟩ ∧ Cursor upper r old next (ptr + word k) xs.length := by
  induction k generalizing q ptr with
  | zero =>
    rw [Nat.zero_add] at atByte ⊢
    rw [show ptr + word 0 = ptr from BitVec.add_zero _]
    exact ⟨q, .refl, atByte⟩
  | succ k ih =>
    rw [Nat.succ_add] at atByte ⊢
    rw [shortContent, List.replicate_succ, List.cons_append] at range
    have span := range.live
    have single := pairAccess (addr := ptr) (by omega)
    have run : ∃ next, CheckedTrace permissions ⟨scalarSite upper (k + xs.length + 1), q, m⟩
        ⟨scalarSite upper (k + xs.length), next, m⟩ ∧
        Cursor upper r old next (ptr + 1) (k + xs.length) := by
      cases upper
      · exact lowerStep image atByte (by omega) single range.opcode
      exact upperStep image atByte (by omega) single range.opcode
    obtain ⟨u, step, more⟩ := run
    have tail : Core.ScriptRange m (ptr + 1) stop (shortContent xs k) :=
      range.drop (k := 1) (by simp)
    have start : 0x4000000 ≤ (ptr + 1).toNat := by simp; omega
    obtain ⟨v, path, live⟩ := ih more (by omega) tail start
    rw [BitVec.add_assoc, show (1 : Word) + word k = word k.succ by
      rw [BitVec.add_comm]; exact offset k 1] at live
    exact ⟨v, step.trans path, live⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
