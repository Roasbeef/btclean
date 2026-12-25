import BtcLean.Impl.ISA.X86.PayToHashSteps
import BtcLean.Impl.ISA.X86.PayToHashStands

/-!
  # The unlocking script of a P2SH spend on x86-64

  Checked claims:
  * The loop runs a script of data pushes to its end.
  * The items lie on the stack in the order of the pushes.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Script (Token)
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend (PushSequence pushBounds)
open BtcLean.Impl.ISA.X86.Execute

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {k : Site} {c : Cursor} {t : State}
  {v : View} {first : Memory} {cost : Nat} {xs old : List (List UInt8)} {tokens : List Token}

/-- The loop runs data pushes up to the end of the script. -/
theorem pushes (h : Here p H I first k c xs old v cost t)
    (seq : PushSequence (c.bytes.drop c.pos) tokens) (few : xs.length + tokens.length ≤ 1000)
    (bound : c.bytes.length ≤ 10000) :
    CheckedArrives p t fun u => ∃ ordinal, Gone p H I first k
      { c with
        pos := c.bytes.length, items := xs.length + tokens.length, ordinal := ordinal }
      (xs ++ tokens.map Token.data) old v cost u := by
  induction tokens generalizing c xs t with
  | nil =>
    obtain ⟨J, ready, -⟩ := h
    have := ready.step.remaining.1
    have none := seq.nil_iff.mpr rfl
    rw [List.drop_eq_nil_iff] at none
    omega
  | cons token tokens ih =>
    obtain ⟨J, ready, s⟩ := h
    have inside := ready.step.remaining.1
    rw [List.drop_eq_getElem_cons inside] at seq
    obtain ⟨head, rest, more, eq, read, pos, short, next⟩ := seq.read
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    refine arrives_bind (push_step ready s.on (by simp at few; omega) bound read
      (.inl (pushBounds read pos)) short s.text) fun u went => ?_
    have gone := s.went went ⟨rfl, rfl, rfl, rfl⟩
    rw [Nat.add_zero] at gone
    have suffix := (Token.read_consumes read).2.2.1
    rw [← List.drop_eq_getElem_cons inside, List.drop_drop] at suffix
    have fits : c.pos + token.byteSize ≤ c.bytes.length := by
      have total := (Token.read_consumes read).2.2.2
      rw [← List.drop_eq_getElem_cons inside, List.length_drop] at total
      omega
    simp only [List.length_cons] at few
    cases tokens with
    | nil =>
      have none := next.nil_iff.mpr rfl
      rw [suffix, List.drop_eq_nil_iff] at none
      have done : c.pos + token.byteSize = c.bytes.length := by omega
      rw [done] at gone
      refine ⟨by rw [gone.choose_spec.1.step.entry.1]; decide, u, .refl, c.ordinal, ?_⟩
      simpa using gone
    | cons second others =>
      have more : c.pos + token.byteSize < c.bytes.length := by
        by_contra! stop
        rw [← List.drop_eq_nil_iff, ← suffix] at stop
        exact List.cons_ne_nil _ _ (next.nil_iff.mp stop)
      refine arrives_bind (gone.next (by simp) (by simp; omega) bound more (suffix ▸ next.parses))
        fun w here => ?_
      refine arrives_mono (ih here (suffix ▸ next) (by simp at few ⊢; omega) bound)
        fun w ⟨ordinal, gone⟩ => ⟨ordinal, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1] using gone

end BtcLean.Impl.ISA.X86.PayToHash
