import BtcLean.Impl.ISA.TokenizerTables

/-!
  # Induction for the linked OP_SUCCESS scanners

  A false result from Next covers both an exhausted cursor and a malformed
  push. Only a successful read publishes an opcode. The scanner examines
  that opcode before deciding whether it needs another token.

  Checked claims:
  * A finite step for each whole token, including a stop on an empty or
    malformed suffix, gives the OP_SUCCESS result for every byte string.
-/

namespace BtcLean.Impl.ISA.Scan

open BtcLean.Script BtcLean.Impl.Btcd.RiscV

/-- The scanner's projection of Next stops on either exhaustion or a failed read. -/
def read : List UInt8 → Option (Token × List UInt8)
  | [] => none
  | op :: tail => Token.read op tail

/-- The Boolean observed by the caller is true exactly for a found opcode. -/
def found (bytes : List UInt8) : Bool :=
  decide (OpSuccessScan.scan bytes = .found)

/-- Next reports the low result byte, and on success publishes the linked
record and leaves the tokenizer ready to read from the remaining suffix. -/
def Report (ready : List UInt8 → Memory → Prop) (bytes : List UInt8)
    (m : Memory) (field table : Word) (low : BitVec 8) : Prop :=
  match read bytes with
  | none => low = 0
  | some (t, rest) => low = 1 ∧ readLE m field 8 = Tokenizer.record table t.opcode ∧ ready rest m

/-- A scanner that stops on a failed read, accepts a success opcode and otherwise
continues on the suffix after the entire token computes the Lean scan result. -/
theorem induction_on_tokens (P : List UInt8 → Bool → Prop)
    (step : ∀ bytes b, (match read bytes with
      | none => b = false
      | some (t, rest) => if isOpSuccess t.opcode then b = true else P rest b) → P bytes b)
    (bytes : List UInt8) : P bytes (found bytes) := by
  apply step
  cases bytes with
  | nil => simp [read, found, OpSuccessScan.scan]
  | cons op tail =>
    rw [read]
    by_cases success : isOpSuccess op = true
    · rw [read_of_isOpSuccess success, found, OpSuccessScan.scan]
      simp [success]
    · unfold found
      rw [OpSuccessScan.scan, ite_eq_right success]
      cases h : Token.read op tail with
      | none => simp
      | some result =>
        obtain ⟨t, rest⟩ := result
        simp only [(Token.read_consumes h).1, ite_eq_right success]
        exact induction_on_tokens P step rest
termination_by bytes.length
decreasing_by exact Token.read_progress h

end BtcLean.Impl.ISA.Scan
