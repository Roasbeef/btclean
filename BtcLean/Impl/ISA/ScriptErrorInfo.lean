import BtcLean.Impl.Btcd.RiscV.Text
import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The concrete Go error types at the btcd CHECKSIG caller

  The script-error conversion already supplies the size word of the Go
  struct. The additional descriptor bytes start immediately after that
  word. The pointer descriptor identifies the type of the destination
  object addressed by errors.As.

  Checked claims:
  * On both pins, the target element is the concrete txscript.Error type.
  * The parse error has a different concrete type in its interface table.
    These data reads do not by themselves determine the result of errors.As.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The Go allocation and pointer descriptors describe the target struct.
The two interface tables name the same interface but distinct concrete types. -/
structure ScriptErrorInfo (m : Memory) (typ ptr table source : Word) : Prop where
  /-- The destination struct occupies 24 bytes. -/
  size : readLE m typ 8 = 24
  /-- Its pointer prefix occupies the first 16 bytes. -/
  ptrs : readLE m (typ + 8) 8 = 16
  /-- The struct is eight-byte aligned. -/
  align : readLE m (typ + 21) 1 = 8
  /-- Its pinned Go kind is struct. -/
  kind : readLE m (typ + 23) 1 = 25
  /-- A pointer occupies eight bytes. -/
  pointerSize : readLE m ptr 8 = 8
  /-- The whole word holds a pointer. -/
  pointerPrefix : readLE m (ptr + 8) 8 = 8
  /-- The pointer is eight-byte aligned. -/
  pointerAlign : readLE m (ptr + 21) 1 = 8
  /-- Its pinned Go kind is pointer. -/
  pointerKind : readLE m (ptr + 23) 1 = 22
  /-- The pointer's element type is the script-error type. -/
  element : readLE m (ptr + 48) 8 = typ
  /-- The script-error interface table names the same concrete type. -/
  concrete : readLE m (table + 8) 8 = typ
  /-- Both interface tables identify the same interface. -/
  same : readLE m table 8 = readLE m source 8
  /-- The source error's concrete type differs from the destination. -/
  different : readLE m (source + 8) 8 ≠ typ

variable {m : Memory}

/-- On RV64, the parse error and the destination of errors.As
have different concrete types in the installed interface tables. -/
theorem ScriptErrorInfo.rv64 (size : readLE m btcdRV64ScriptErrorTypeBase 8 = 24)
    (rest : Text.Mapped (btcdRV64ScriptErrorTypeBase + 8)
      (btcdRV64ScriptErrorType.extract 8 24) m)
    (target : Text.Mapped btcdRV64ScriptErrorPointerTypeBase btcdRV64ScriptErrorPointerType m)
    (table : Text.Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab m)
    (source : Text.Mapped btcdRV64ErrorStringITabBase btcdRV64ErrorStringITab m) :
    ScriptErrorInfo m btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorPointerTypeBase
      btcdRV64ErrorITabBase btcdRV64ErrorStringITabBase := by
  have a := Text.readText (by decide +kernel) rest
  have b := Text.readText (by decide +kernel) target
  have c := Text.readText (by decide +kernel) table
  have d := Text.readText (by decide +kernel) source
  refine ⟨size, (a 0 8 (by decide +kernel)).trans (by decide +kernel),
    (a 13 1 (by decide +kernel)).trans (by decide +kernel),
    (a 15 1 (by decide +kernel)).trans (by decide +kernel),
    (b 0 8 (by decide +kernel)).trans (by decide +kernel),
    (b 8 8 (by decide +kernel)).trans (by decide +kernel),
    (b 21 1 (by decide +kernel)).trans (by decide +kernel),
    (b 23 1 (by decide +kernel)).trans (by decide +kernel),
    (b 48 8 (by decide +kernel)).trans (by decide +kernel),
    (c 8 8 (by decide +kernel)).trans (by decide +kernel), ?_, ?_⟩
  · exact (c 0 8 (by decide +kernel)).trans
      ((by decide +kernel : _ = _).trans (d 0 8 (by decide +kernel)).symm)
  erw [d 8 8 (by decide +kernel)]
  decide +kernel

/-- On x86-64, the parse error and the destination of errors.As
have different concrete types in the installed interface tables. -/
theorem ScriptErrorInfo.amd64 (size : readLE m btcdAMD64ScriptErrorTypeBase 8 = 24)
    (rest : Text.Mapped (btcdAMD64ScriptErrorTypeBase + 8)
      (btcdAMD64ScriptErrorType.extract 8 24) m)
    (target : Text.Mapped btcdAMD64ScriptErrorPointerTypeBase btcdAMD64ScriptErrorPointerType m)
    (table : Text.Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab m)
    (source : Text.Mapped btcdAMD64ErrorStringITabBase btcdAMD64ErrorStringITab m) :
    ScriptErrorInfo m btcdAMD64ScriptErrorTypeBase btcdAMD64ScriptErrorPointerTypeBase
      btcdAMD64ErrorITabBase btcdAMD64ErrorStringITabBase := by
  have a := Text.readText (by decide +kernel) rest
  have b := Text.readText (by decide +kernel) target
  have c := Text.readText (by decide +kernel) table
  have d := Text.readText (by decide +kernel) source
  refine ⟨size, (a 0 8 (by decide +kernel)).trans (by decide +kernel),
    (a 13 1 (by decide +kernel)).trans (by decide +kernel),
    (a 15 1 (by decide +kernel)).trans (by decide +kernel),
    (b 0 8 (by decide +kernel)).trans (by decide +kernel),
    (b 8 8 (by decide +kernel)).trans (by decide +kernel),
    (b 21 1 (by decide +kernel)).trans (by decide +kernel),
    (b 23 1 (by decide +kernel)).trans (by decide +kernel),
    (b 48 8 (by decide +kernel)).trans (by decide +kernel),
    (c 8 8 (by decide +kernel)).trans (by decide +kernel), ?_, ?_⟩
  · exact (c 0 8 (by decide +kernel)).trans
      ((by decide +kernel : _ = _).trans (d 0 8 (by decide +kernel)).symm)
  erw [d 8 8 (by decide +kernel)]
  decide +kernel

end BtcLean.Impl.ISA
