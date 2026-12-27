import Batteries.Tactic.OpenPrivate
import BtcLean.Impl.ISA.X86.Decode

/-!
  # Destination register bounds for the linked x86-64 decoder

  Register numbers are natural numbers in the instruction model.
  Instructions parsed from bytes can only target the sixteen
  architectural registers in their bank. Opening the decoder's private
  parsers here lets us use the existing decode unchanged.

  Checked claims:
  * Every decoded destination fits the GPR or XMM register file.
-/

namespace BtcLean.Impl.ISA.X86

/-- A register destination fits the sixteen general-purpose registers. -/
def Operand.Bounded : Operand → Prop
  | .reg i => i < 16
  | _ => True

/-- Explicit register writes fit the relevant register bank. -/
def Instruction.Bounded : Instruction → Prop
  | .mov _ d _ | .setcc _ d | .add _ d _ | .sub _ d _ | .xor _ d _ | .band _ d _
  | .neg _ d | .inc _ d | .dec _ d | .shl d _ | .sar d _ | .shr d _ => d.Bounded
  | .pop d | .movdqu d _ | .movdqaRip d _ | .movdqaStack d _ | .movq d _ | .punpcklqdq d _
  | .clearXmm d | .movzx _ d _ | .movsxd d _ | .lea _ d _ | .bor _ d _ | .orByte d _
  | .borImm _ d _ | .cmov _ d _ | .imul d _ | .shrOne32 d | .shlCl d | .cmova32 d _
  | .shrCl d
  | .sbb d _ | .notReg d | .imulImm _ d _ _ | .shr32 d _ | .shl32 d _ | .not32 d
  | .cmov32 _ d _ | .movdqaReg d _ | .shufpdOne d _ | .movdqaFrame d _
  | .sbb32 d _ | .rolCl d | .shl32Cl d => d < 16
  | _ => True

open private Parser byte address extend modRM regular escape parseRemaining parse exactUsing
  parseWriter from BtcLean.Impl.ISA.X86.Decode

private def Ensures {α : Type} (p : Parser α) (Q : α → Prop) :=
  ∀ s t v, p.run s = some (v, t) → Q v

private theorem next {α β : Type} {p : Parser α} {f : α → Parser β} {Q : β → Prop}
    (h : ∀ x, Ensures (f x) Q) : Ensures (p >>= f) Q := by
  intro s t v eq
  change (p.run s).bind (fun a => (f a.1).run a.2) = some (v, t) at eq
  cases a : p.run s with
  | none => simp [a] at eq
  | some a' =>
    rw [a] at eq
    exact h a'.1 a'.2 t v eq

private theorem finishP {α : Type} {a : α} {Q : α → Prop} (h : Q a) :
    Ensures (pure a) Q := by
  intro s t v eq
  change some (a,s) = some (v,t) at eq
  cases eq
  exact h

private theorem failed {α : Type} {Q : α → Prop} : Ensures failure Q := by
  intro s t v eq
  change none = some (v,t) at eq
  contradiction

private theorem extended {n : Nat} (h : n < 8) (b : Bool) : extend n b < 16 := by
  unfold extend
  split <;> omega

private theorem branch {α : Type} {c : Prop} [Decidable c] {p q : Parser α}
    {Q : α → Prop} (left : Ensures p Q) (right : Ensures q Q) :
    Ensures (if c then p else q) Q := by
  split <;> assumption

private theorem addr (fs : Bool) (rex mode rm : Nat) (h : rm < 8) :
    Ensures (address fs rex mode rm) Operand.Bounded := by
  unfold address
  split
  · apply next
    intro
    exact finishP (extended h _)
  dsimp only
  repeat' first
    | with_reducible apply branch
    | (with_reducible apply next; intro)
    | (apply finishP; exact True.intro)

private theorem withArgs {fs : Bool} {rex : Nat}
    {f : Nat × Operand → Parser Instruction}
    (h : ∀ g a, g < 8 → a.Bounded → Ensures (f (g, a)) Instruction.Bounded) :
    Ensures (modRM fs rex >>= f) Instruction.Bounded := by
  intro s t v eq
  change ((modRM fs rex).run s).bind (fun a => (f a.1).run a.2) = some (v, t) at eq
  cases arg : (modRM fs rex).run s with
  | none => simp [arg] at eq
  | some arg' =>
    rw [arg] at eq
    suffices arg'.1.1 < 8 ∧ arg'.1.2.Bounded by
      exact h _ _ this.1 this.2 arg'.2 t v eq
    unfold modRM at arg
    change (byte.run s).bind (fun a =>
      ((address fs rex (a.1 / 64) (a.1 % 8)).run a.2).bind (fun b =>
        some ((a.1 / 8 % 8, b.1), b.2))) = some arg' at arg
    cases bb : byte.run s with
    | none => simp [bb] at arg
    | some pair =>
      rw [bb] at arg
      simp only [Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at arg
      obtain ⟨_, a, rfl⟩ := arg
      exact ⟨Nat.mod_lt _ (by decide), addr fs rex _ _ (Nat.mod_lt _ (by decide)) _ _ _ a⟩

private theorem safeRegular (fs : Bool) (rex code : Nat) :
    Ensures (regular fs rex code) Instruction.Bounded := by
  unfold regular
  apply withArgs
  intro g a hg ha
  dsimp only
  split
  all_goals
    repeat' first
      | with_reducible apply branch
      | (with_reducible apply next; intro)
      | with_reducible apply failed
      | with_reducible apply finishP
      | split
  all_goals
    simp only [Instruction.Bounded, Operand.Bounded] at *
  all_goals first
    | trivial
    | exact extended hg _
    | omega
    | (rename_i eq; cases eq; exact ha)

private theorem safeEscape (rex : Nat) : Ensures (escape rex) Instruction.Bounded := by
  unfold escape
  apply next
  intro code
  apply branch
  · apply next
    intro
    exact finishP True.intro
  apply withArgs
  intro g a hg ha
  dsimp only
  split
  all_goals
    repeat' first
      | with_reducible apply branch
      | (with_reducible apply next; intro)
      | with_reducible apply failed
      | with_reducible apply finishP
      | split
  all_goals simp only [Instruction.Bounded, Operand.Bounded] at *
  all_goals first | trivial | exact extended hg _ | omega

private theorem failBind {α β : Type} {f : α → Parser β} {Q : β → Prop} :
    Ensures (failure >>= f) Q := by
  intro s t v eq
  change none = some (v,t) at eq
  contradiction

private theorem safeRemaining (first : Nat) :
    Ensures (parseRemaining first) Instruction.Bounded := by
  unfold parseRemaining
  repeat' first
    | with_reducible apply safeEscape
    | with_reducible apply safeRegular
    | with_reducible apply branch
    | with_reducible apply failBind
    | (with_reducible apply withArgs; intro g a hg ha)
    | (with_reducible apply next; intro)
    | with_reducible apply failed
    | (with_reducible apply finishP; simp only [Instruction.Bounded, Operand.Bounded]
       all_goals first | trivial | (apply extended; omega) | omega)
    | split
  all_goals
    apply finishP
    apply extended
    simp only [Prod.mk.injEq] at *
    omega

private theorem safeParse : Ensures parse Instruction.Bounded := by
  unfold parse
  repeat' first
    | with_reducible apply safeRemaining
    | with_reducible apply branch
    | with_reducible apply failBind
    | (with_reducible apply next; intro)
    | with_reducible apply failed
    | (with_reducible apply finishP; simp only [Instruction.Bounded] <;> decide)
    | split

/-- Each exact successful decode has an in-range destination. -/
theorem decodeExact_bounded {bytes : List (BitVec 8)} {op : Instruction}
    (ok : decodeExact bytes = some op) : op.Bounded := by
  unfold decodeExact exactUsing at ok
  cases h : parseWriter.run bytes with
  | none => simp [h] at ok
  | some p =>
    obtain ⟨inst, rest⟩ := p
    cases rest with
    | cons _ _ => simp [h] at ok
    | nil =>
      by_cases small : bytes.length ≤ 15
      · simp [h, guard, small] at ok
        subst op
        change parseWriter bytes = _ at h
        unfold parseWriter at h
        split at h
        · have eq := congrArg Prod.fst (Option.some.inj h)
          change Instruction.callReg 2 = inst at eq
          rw [← eq]
          trivial
        · exact safeParse bytes [] inst h
      · simp [h, guard, small] at ok
        contradiction

/-- Incremental instruction fetch selects only in-range destinations. -/
theorem firstDecode_bounded {bytes : Nat → List (BitVec 8)} {op : Instruction}
    {n budget : Nat} (ok : firstDecode bytes budget = some (op, n)) : op.Bounded := by
  induction budget with
  | zero => contradiction
  | succ k ih =>
    rw [firstDecode] at ok
    cases h : firstDecode bytes k with
    | none =>
      rw [h] at ok
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at ok
      obtain ⟨_, exactRead, rfl, _⟩ := ok
      exact decodeExact_bounded exactRead
    | some a =>
      rw [h] at ok
      exact ih (h.trans ok)

end BtcLean.Impl.ISA.X86
