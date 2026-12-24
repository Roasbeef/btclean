import BtcLean.Impl.ISA.RV64.RecordCursor

/-!
  # The limits of the current script of the btcd script engine

  The index lies inside the table, and the separator position lies inside the
  script.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

/-- The facts about the current script that do not depend on the memory. -/
structure Cursor.Fits (cur : Cursor) (script : List UInt8) : Prop where
  /-- The current script exists. -/
  inside : cur.index < cur.count ∧ cur.count < 2 ^ 63
  /-- The slice record is aligned. -/
  aligned : cur.record.toNat % 8 = 0
  /-- The script fits its capacity, which is a valid Go slice capacity. -/
  room : script.length ≤ cur.cap ∧ cur.cap < 2 ^ 63
  /-- The separator lies inside the script. -/
  cut : cur.sep ≤ script.length

end BtcLean.Impl.ISA.RV64.SigParse
