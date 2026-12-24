import BtcLean.Impl.ISA.Spend.LegacySigning
import BtcLean.Impl.ISA.Spend.ScriptSeparators

/-!
  # Script codes after separator removal

  The legacy signature hash writes the length of the script code without its
  separators, and then the bytes without them. btcd removes the separators
  first and then serializes an ordinary byte string. Both agree if every token
  can be read.

  Checked claims:
  * The bytes of a token give the same token in front of any other bytes.
  * A script made of complete tokens keeps parsing after separator removal.
  * Its removed script contains no separator.
  * The legacy digest of the script equals the digest of the removed script,
    and the removed script is serialized as an ordinary script.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Serialize
open BtcLean.Script.Sighash

variable {code tail rest more : List UInt8} {op : UInt8} {tok : Token}

/-- The bytes of a token give the same token in front of any other bytes. -/
theorem read_append (read : Token.read op tail = some (tok, rest)) (more : List UInt8) :
    ∃ chunk, op :: tail = op :: (chunk ++ rest) ∧
      (op :: tail).take tok.byteSize = op :: chunk ∧
      Token.read op (chunk ++ more) = some (tok, more) := by
  have eaten := Token.read_consumes read
  unfold Token.read at read
  cases field : decodeBitVecLE (Token.lengthFieldSize op) tail with
  | none => simp [field] at read
  | some pair =>
    obtain ⟨value, body⟩ := pair
    let n := (Token.directPushLength op).getD value.toNat
    rw [field] at read
    change (if (body.take n).length = n then some (Token.mk op (body.take n), body.drop n)
      else none) = some (tok, rest) at read
    split at read
    · rename_i full
      cases read
      have input := decodeBitVecLE_canonical _ _ _ _ field
      refine ⟨encodeBitVecLE _ value ++ body.take n, ?_, ?_, ?_⟩
      · rw [input, List.append_assoc, List.take_append_drop]
      · have size : (encodeBitVecLE _ value).length = Token.lengthFieldSize op :=
          encodeBitVecLE_length _ _
        rw [input, show (Token.mk op (body.take n)).byteSize =
          (encodeBitVecLE _ value ++ body.take n).length + 1 by
            simp only [Token.byteSize, List.length_append, size]; omega, List.take_succ_cons]
        congr 1
        have parts : encodeBitVecLE _ value ++ body =
            (encodeBitVecLE _ value ++ body.take n) ++ body.drop n := by
          rw [List.append_assoc, List.take_append_drop]
        rw [parts]
        exact List.take_left' (by simp [List.length_append])
      unfold Token.read
      rw [List.append_assoc, decodeBitVecLE_encodeBitVecLE]
      change (if ((body.take n ++ more).take n).length = n then
        some (Token.mk op ((body.take n ++ more).take n), (body.take n ++ more).drop n)
        else none) = _
      rw [List.take_left' full, List.drop_left' full, ite_eq_left full]
    · cases read

/-- Reading a token relates the counts and bytes of the two suffixes. -/
private theorem counted (read : Token.read op tail = some (tok, rest)) :
    countCodeSeparators (op :: tail) =
      (if op = opCodeSeparator then 1 else 0) + countCodeSeparators rest := by
  rw [countCodeSeparators]
  split
  · rename_i bad
    rw [read] at bad
    cases bad
  rename_i _ _ good
  rw [read] at good
  cases good
  rfl

private theorem removed (read : Token.read op tail = some (tok, rest)) :
    removeCodeSeparators (op :: tail) =
      (if op = opCodeSeparator then [] else (op :: tail).take tok.byteSize) ++
        removeCodeSeparators rest := by
  rw [removeCodeSeparators]
  split
  · rename_i bad
    rw [read] at bad
    cases bad
  rename_i _ _ good
  rw [read] at good
  cases good
  rfl

private theorem separator (read : Token.read opCodeSeparator tail = some (tok, rest)) :
    tok.byteSize = 1 := by
  have plain : Token.read opCodeSeparator tail = some (⟨opCodeSeparator, []⟩, tail) := rfl
  rw [plain] at read
  cases read
  rfl

/-- Four facts about the removed script, by recursion over the tokens. -/
private theorem facts : ∀ (code : List UInt8), Parses code →
    (removeCodeSeparators code).length + countCodeSeparators code = code.length ∧
    Parses (removeCodeSeparators code) ∧ countCodeSeparators (removeCodeSeparators code) = 0 ∧
    removeCodeSeparators (removeCodeSeparators code) = removeCodeSeparators code
  | [], _ => by simp [removeCodeSeparators, countCodeSeparators, parses_nil]
  | op :: tail, parses => by
    obtain ⟨tok, rest, read, valid⟩ := (parses_cons op tail).mp parses
    obtain ⟨size, again, none, same⟩ := facts rest valid
    have width := (Token.read_consumes read).2.2.2
    rw [removed read, counted read]
    by_cases sep : op = opCodeSeparator
    · subst sep
      have one := separator read
      rw [ite_eq_left rfl, ite_eq_left rfl, List.nil_append]
      exact ⟨by omega, again, none, same⟩
    obtain ⟨chunk, _, first, splice⟩ := read_append read (removeCodeSeparators rest)
    rw [ite_eq_right sep, ite_eq_right sep, first, List.cons_append]
    refine ⟨?_, (parses_cons _ _).mpr ⟨_, _, splice, again⟩, ?_, ?_⟩
    · have count := congrArg List.length first
      rw [List.length_take] at count
      simp only [List.length_cons, List.length_append] at count width ⊢
      omega
    · rw [counted splice, ite_eq_right sep, none]
    rw [removed splice, ite_eq_right sep, same, ← List.cons_append]
    congr 1
    have next := (Token.read_consumes splice).2.2
    have count := next.2
    rw [← List.cons_append, List.length_append] at count
    exact List.take_left' (by omega)
termination_by code => code.length
decreasing_by exact Token.read_progress read

/-- The removed script parses. -/
theorem Parses.stripped (parses : Parses code) : Parses (removeCodeSeparators code) :=
  (facts code parses).2.1

/-- The removed script has the length that the legacy serialization writes. -/
theorem Parses.length_stripped (parses : Parses code) :
    (removeCodeSeparators code).length = code.length - countCodeSeparators code := by
  have := (facts code parses).1
  omega

/-- The legacy serialization of the script is that of the removed script. -/
theorem Parses.serialize (parses : Parses code) :
    serializeLegacyScriptCode (removeCodeSeparators code) = serializeLegacyScriptCode code := by
  obtain ⟨_, _, none, same⟩ := facts code parses
  rw [serializeLegacyScriptCode, serializeLegacyScriptCode, none, same, parses.length_stripped,
    Nat.sub_zero]

/-- The removed script as a value of the script type. -/
def strippedScript (code : List UInt8) (bound : (removeCodeSeparators code).length < 2 ^ 64) :
    Script := ⟨⟨removeCodeSeparators code, bound⟩⟩

/-- The removed script is serialized as an ordinary script. -/
theorem Parses.encode (parses : Parses code)
    (bound : (removeCodeSeparators code).length < 2 ^ 64) :
    serializeLegacyScriptCode (strippedScript code bound).code.val =
      Codec.encode (strippedScript code bound) := by
  obtain ⟨_, _, none, same⟩ := facts code parses
  change serializeLegacyScriptCode (removeCodeSeparators code) = _
  rw [serializeLegacyScriptCode, none, same, Nat.sub_zero]
  exact serializeScriptCode_eq_encode (strippedScript code bound)

/-- The legacy digest reads the script code only through its serialization. -/
theorem Parses.legacy (parses : Parses code) (body : TxBody) (index : Nat) (hashType : UInt32) :
    legacyBody (removeCodeSeparators code) body index hashType =
      legacyBody code body index hashType := by
  simp only [legacyBody, legacyPreimage, legacyInputs, serializeLegacyInput, parses.serialize]

end BtcLean.Impl.ISA.Spend
