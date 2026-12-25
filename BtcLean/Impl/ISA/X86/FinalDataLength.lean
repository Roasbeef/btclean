import BtcLean.Impl.ISA.X86.FinalDataReturn

/-!
  # The length of an input script and its last push

  btcd compares the input script of a nested witness program with the canonical push
  of the program. For a script with only pushes, the lengths decide this comparison.

  Checked claims:
  * The data of the last push is shorter than the script.
  * If only one byte is not data of the last push, then the script is the direct push
    of this data.
-/

namespace BtcLean.Impl.ISA.X86.FinalData

open BtcLean.Script (Token)

variable {sig : List UInt8} {t : Token}

/-- The data of each token is shorter than the script. -/
theorem token_short (bytes : List UInt8) (mem : t ∈ Token.readAll bytes) :
    t.data.length + 1 ≤ bytes.length := by
  match bytes with
  | [] => simp [Token.readAll] at mem
  | op :: tail =>
    cases read : Token.read op tail with
    | none => simp [Token.readAll_of_read_none read] at mem
    | some pair =>
      obtain ⟨first, rest⟩ := pair
      have count := (Token.read_consumes read).2.2.2
      unfold Token.byteSize at count
      rw [Token.readAll_of_read_some read, List.mem_cons] at mem
      rcases mem with rfl | mem
      · omega
      · have := token_short rest mem
        omega
termination_by bytes.length
decreasing_by exact Token.read_progress read

/-- A token without a length field that has data is a direct push of the data. -/
private theorem direct {op : UInt8} {tail rest : List UInt8}
    (read : Token.read op tail = some (t, rest)) (none : Token.lengthFieldSize op = 0)
    (some' : t.data ≠ []) : op = UInt8.ofNat t.data.length := by
  unfold Token.read at read
  cases field : Serialize.decodeBitVecLE (Token.lengthFieldSize op) tail with
  | none => simp [field] at read
  | some pair =>
    obtain ⟨value, body⟩ := pair
    have zero : value.toNat = 0 := by
      have := value.isLt
      simp only [none] at this
      omega
    simp only [field, Option.bind_eq_bind, Option.bind_some, zero] at read
    split at read
    · next fits =>
      cases read
      rw [fits]
      unfold Token.directPushLength at fits some' ⊢
      split at some'
      · next low => simp [low]
      · simp at some'
    · cases read

/-- If a script with only pushes has one byte more than the data of its last push, then
it is the direct push of this data. -/
theorem last_push (pushes : Script.isPushOnly sig = true) (some' : (last sig).data ≠ [])
    (one : sig.length = (last sig).data.length + 1) :
    sig = UInt8.ofNat (last sig).data.length :: (last sig).data := by
  match sig with
  | [] => simp at one
  | op :: tail =>
    rw [Script.isPushOnly] at pushes
    split at pushes
    · cases pushes
    next t rest read =>
    have ⟨_, body, _, count⟩ := Token.read_consumes read
    unfold Token.byteSize at count
    rw [last, Token.readAll_of_read_some read] at one some' ⊢
    by_cases nil : Token.readAll rest = []
    · rw [nil, List.getLast?_singleton, Option.getD_some] at one some' ⊢
      have none : Token.lengthFieldSize t.opcode = 0 := by omega
      have empty : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      have same := (Token.read_consumes read).1
      rw [same] at none
      rw [none, empty, List.append_nil, List.drop_zero] at body
      rw [← direct read none some', body]
    · have mem : (t :: Token.readAll rest).getLast?.getD ⟨0, []⟩ ∈ Token.readAll rest := by
        rw [List.getLast?_cons, Option.getD_some, List.getLast?_eq_some_getLast nil,
          Option.getD_some]
        exact List.getLast_mem nil
      have := token_short rest mem
      omega

end BtcLean.Impl.ISA.X86.FinalData
