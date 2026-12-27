import BtcLean.Impl.ISA.RV64.Chain.Go.Given
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.Symbolic.Region

/-!
  # The global variables that btcd's decoders read

  These variables lie in the writable part of the binary. The program sets them
  before `main` starts, and no function changes them after that. Their values
  are an assumption about the start of the program and not a part of the code.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The method table of an error that has only a text. -/
abbrev errorStringTable : Word := 0x5d5208#64

/-- The method table of an error about a message. -/
abbrev messageErrorTable : Word := 0x5d6420#64

/-- The variables have the values that the start of the program gives them. -/
structure ReadGlobals (G : Program) (S : Given) : Prop where
  /-- The errors `ErrShortBuffer`, `EOF` and `ErrUnexpectedEOF` of the package `io`
  can be read. -/
  errors_shown : Shown G.p.readable 8 (0xa5e950#64, 48)
  /-- No function changes them. -/
  errors_own : Within S.I (0xa5e950#64, 48)
  /-- `EOF` is an error with a text. -/
  eof : readLE S.start 0xa5e960#64 8 = errorStringTable
  /-- So is `ErrUnexpectedEOF`. -/
  unexpected : readLE S.start 0xa5e970#64 8 = errorStringTable
  /-- The format of the message about a number that is longer than necessary. -/
  format_shown : Shown G.p.readable 8 (0xa5ec30#64, 16)
  /-- No function changes it. -/
  format_own : Within S.I (0xa5ec30#64, 16)
  /-- It is a constant of the binary. -/
  format : readLE S.start 0xa5ec30#64 8 = 0x5c03a4#64
  /-- Its length. -/
  format_len : readLE S.start 0xa5ec38#64 8 = 77#64
  /-- The error about a script buffer without room can be read. -/
  full_shown : Shown G.p.readable 8 (0xa5ec20#64, 16)
  /-- No function changes it. -/
  full_own : Within S.I (0xa5ec20#64, 16)
  /-- It is an error with a text. -/
  full : readLE S.start 0xa5ec20#64 8 = errorStringTable
  /-- The pointer to the local time zone. -/
  zone_shown : Shown G.p.readable 8 (0xa5d018#64, 8)
  /-- No function changes it. -/
  zone_own : Within S.I (0xa5d018#64, 8)
  /-- It is a constant of the binary. -/
  zone : readLE S.start 0xa5d018#64 8 = localZone
  /-- The error about a transaction with a flag and without a witness can be read. -/
  superfluous_shown : Shown G.p.readable 8 (0xa77600#64, 16)
  /-- No function changes it. -/
  superfluous_own : Within S.I (0xa77600#64, 16)
  /-- It is an error about a message. -/
  superfluous : readLE S.start 0xa77600#64 8 = messageErrorTable

end BtcLean.Impl.ISA.RV64.Decode
