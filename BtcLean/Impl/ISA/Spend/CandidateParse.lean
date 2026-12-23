import BtcLean.Impl.ISA.Spend.PushOnly
import BtcLean.Script.SigOps.Templates

/-!
  # Tokenization at the script-hash check

  The template test inspects the length and three opcode positions.
  Its middle twenty bytes are unconstrained. A failed token read in
  scriptSig forces a negative answer from the push-only check.

  Checked claims:
  * Every matching P2SH script parses completely.
  * A malformed script is never push-only.
-/

namespace BtcLean.Impl.ISA.Spend

open Script

/-- A matching P2SH locking script consists of HASH160, a complete
direct push of twenty arbitrary bytes and EQUAL. -/
theorem parses_of_scriptHash {pk : List UInt8} (hash : isPayToScriptHash pk = true) :
    Parses pk := by
  simp only [isPayToScriptHash, Bool.and_eq_true, beq_iff_eq] at hash
  obtain ⟨⟨⟨size, first⟩, second⟩, last⟩ := hash
  match pk with
  | [] | [_] => simp at size
  | a :: b :: rest =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
      at first second last
    subst a b
    simp only [List.length_cons] at size
    have twenty : (rest.take 20).length = 20 := by rw [List.length_take]; omega
    have endByte : rest.drop 20 = [135] := by
      have len : (rest.drop 20).length = 1 := by rw [List.length_drop]; omega
      have head : (rest.drop 20)[0]? = some 135 := by rw [List.getElem?_drop]; exact last
      obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp len
      rw [hc] at head ⊢
      simp_all
    have eq : rest = rest.take 20 ++ [135] := by
      rw [← endByte, List.take_append_drop]
    have read := Token.read_pushEncoding (data := rest.take 20) (by omega) [135]
    rw [twenty] at read
    rw [eq]
    refine (parses_cons _ _).mpr ⟨⟨169, []⟩, _, rfl, ?_⟩
    refine (parses_cons _ _).mpr ⟨_, _, read, ?_⟩
    exact (parses_cons _ _).mpr ⟨⟨135, []⟩, [], rfl, parses_nil⟩

/-- If an opcode cannot be read, the push-only check returns false. -/
theorem notPushOnly_of_malformed {sig : List UInt8} (bad : ¬Parses sig) :
    isPushOnly sig = false :=
  Bool.eq_false_iff.mpr fun yes => bad (parses_of_isPushOnly yes)

end BtcLean.Impl.ISA.Spend
