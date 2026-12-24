import BtcLean.Impl.ISA.Spend.ScriptDeletion
import BtcLean.Impl.ISA.Spend.ScriptTokens
import BtcLean.Impl.ISA.Spend.SignaturePush

/-!
  # A script without its signature still parses

  btcd hashes the script that is left after the removal of the signature.
  The separator filter of the hash routine agrees with the Script rule only
  for a script that parses. The removal cuts whole tokens, because the pattern
  is itself one push.

  Checked claims:
  * The removal of the push of a signature keeps a script parseable.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

variable {bytes sig : List UInt8}

/-- After one push of the signature the rest of a parseable script parses. -/
private theorem dropped (limit : sig.length ≤ 520) {code : List UInt8} (parses : Parses code)
    (hit : pushEncoding sig <+: code) : Parses (code.drop (pushEncoding sig).length) := by
  obtain ⟨more, rfl⟩ := hit
  obtain ⟨op, extra, eq, _, one⟩ := read_pushEncoding limit
  rw [List.drop_left]
  rw [eq, List.cons_append] at parses
  obtain ⟨tok, rest, read, valid⟩ := (parses_cons _ _).mp parses
  obtain ⟨chunk, whole, _, splice⟩ := read_append one more
  rw [List.append_nil] at whole
  obtain rfl := (List.cons.inj whole).2
  rw [splice] at read
  cases read
  exact valid

private theorem repeated (limit : sig.length ≤ 520) (code : List UInt8) (parses : Parses code) :
    Parses (dropRepeatedPrefix (pushEncoding sig) code) := by
  induction code using dropRepeatedPrefix.induct (pushEncoding sig) with
  | case1 code h ih =>
    rw [dropRepeatedPrefix, dite_eq_left h]
    exact ih (dropped limit parses (List.isPrefixOf_iff_prefix.mp h.2))
  | case2 code h =>
    rw [dropRepeatedPrefix, dite_eq_right h]
    exact parses

private theorem from_parses (limit : sig.length ≤ 520) (code : List UInt8)
    (parses : Parses code) : Parses (findAndDeleteFrom (pushEncoding sig) code) := by
  induction code using findAndDeleteFrom.induct (pushEncoding sig) with
  | case1 code front =>
    rw [findAndDeleteFrom]
    split <;> simp_all [parses_nil]
  | case2 code op tail front stop =>
    have start := repeated limit code parses
    rw [front] at start
    obtain ⟨_, _, read, _⟩ := (parses_cons _ _).mp start
    rw [stop] at read
    cases read
  | case3 code op tail front tok rest read ih =>
    have start := repeated limit code parses
    rw [front] at start
    obtain ⟨_, _, same, valid⟩ := (parses_cons _ _).mp start
    rw [read] at same
    cases same
    have size := (Token.read_consumes read).2.2.2
    obtain ⟨chunk, _, first, splice⟩ :=
      read_append read (findAndDeleteFrom (pushEncoding sig) rest)
    have result : findAndDeleteFrom (pushEncoding sig) code =
        op :: (chunk ++ findAndDeleteFrom (pushEncoding sig) rest) := by
      rw [findAndDeleteFrom]
      split
      · rename_i bad
        rw [front] at bad
        cases bad
      rename_i o t good
      rw [front] at good
      cases good
      split
      · rename_i bad
        rw [read] at bad
        cases bad
      rename_i _ r good
      rw [read] at good
      cases good
      rw [← List.cons_append, ← first]
      congr 2
      omega
    rw [result]
    exact (parses_cons _ _).mpr ⟨_, _, splice, ih valid⟩

/-- The script without the pushes of a signature parses. -/
theorem Parses.deleted (parses : Parses bytes) (limit : sig.length ≤ 520) :
    Parses (findAndDelete bytes (pushEncoding sig)) := by
  unfold findAndDelete
  split
  · exact parses
  exact from_parses limit bytes parses

end BtcLean.Impl.ISA.Spend
