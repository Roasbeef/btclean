import BtcLean.Impl.ISA.RV64.VerifySequencePoolRuntime

/-!
  # Supplying the RV64 heap for a partially read script

  The existing sequence service is indexed by a complete sequence of
  pushes. The prefix before a failed token satisfies that contract.
  The interpreter itself keeps the entire original script.

  Checked claims:
  * Every successful token read splits off its own complete bytes.
  * The deterministic pool serves the exact independently read prefix.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequencePool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Script (Token)
open BtcLean.Serialize

private theorem isolate {op : UInt8} {tail rest : List UInt8} {token : Token}
    (h : Token.read op tail = some (token, rest)) :
    ∃ part, tail = part ++ rest ∧ Token.read op part = some (token, []) := by
  unfold Token.read at h ⊢
  cases hf : decodeBitVecLE (Token.lengthFieldSize op) tail with
  | none => simp [hf] at h
  | some pair =>
    obtain ⟨field, body⟩ := pair
    let n := (Token.directPushLength op).getD field.toNat
    rw [hf] at h
    change (if (body.take n).length = n then some (Token.mk op (body.take n), body.drop n)
      else none) = some (token, rest) at h
    split at h
    · rename_i enough
      cases h
      refine ⟨encodeBitVecLE _ field ++ body.take n, ?_, ?_⟩
      · rw [decodeBitVecLE_canonical _ _ _ _ hf, List.append_assoc, List.take_append_drop]
      rw [decodeBitVecLE_encodeBitVecLE]
      change (if ((body.take n).take n).length = n then
        some (Token.mk op ((body.take n).take n), (body.take n).drop n) else none) = _
      simp [enough]
    contradiction

private theorem completePrefix {bytes : List UInt8} {tokens : List Token}
    (read : Token.readAll bytes = tokens)
    (bounds : ∀ t ∈ tokens, 0 < t.data.length ∧ t.data.length ≤ 520) :
    ∃ pre leftover, bytes = pre ++ leftover ∧ Spend.PushSequence pre tokens := by
  induction tokens generalizing bytes with
  | nil => exact ⟨[], bytes, rfl, .nil⟩
  | cons token more ih =>
    obtain _ | ⟨op, tail⟩ := bytes
    · simp [Token.readAll] at read
    cases parse : Token.read op tail with
    | none => rw [Token.readAll_of_read_none parse] at read; contradiction
    | some pair =>
      obtain ⟨head, rest⟩ := pair
      rw [Token.readAll_of_read_some parse, List.cons.injEq] at read
      obtain ⟨rfl, next⟩ := read
      obtain ⟨⟨pos, size⟩, later⟩ := List.forall_mem_cons.mp bounds
      obtain ⟨part, first, single⟩ := isolate parse
      obtain ⟨pre, leftover, last, seq⟩ := ih next later
      refine ⟨op :: (part ++ pre), leftover, ?_, ?_⟩
      · rw [first, last, List.cons_append, List.append_assoc]
      exact .cons (Script.Interpreter.Token.read_append single) pos size seq

/-- The pool provides all requests for the complete prefix. Its
responder is the same one used by the caller and destructor. -/
theorem suffixRuntime {live : Word → Prop} {bytes : List UInt8}
    (low : SequencePool.Low live) (sp : Word) (s : State)
    (bounds : ∀ t ∈ Token.readAll bytes, 0 < t.data.length ∧ t.data.length ≤ 520)
    (limit : (Token.readAll bytes).length ≤ 1000) :
    Eval.Payload.Sequence.Runtime permissions live respond 0 0x5300 sp s (Token.readAll bytes) := by
  obtain ⟨_, _, _, seq⟩ := completePrefix rfl bounds
  exact runtime low sp s seq (by omega)

end BtcLean.Impl.ISA.RV64.VerifySequencePool
