import BtcLean.Impl.ISA.RV64.RecordCursor

/-!
  # The limits of the current script of the RV64 script engine

  The index lies inside the table, and the separator position lies inside the
  script.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute

set_option maxRecDepth 32768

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
