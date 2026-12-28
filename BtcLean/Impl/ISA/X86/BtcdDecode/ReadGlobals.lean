import BtcLean.Impl.ISA.X86.BtcdDecode.Tables
import BtcLean.Impl.ISA.X86.Chain.Go.HeaderAt

/-!
  # The global variables that btcd's x86-64 decoders read

  These variables lie in the writable part of the binary. The program sets them
  before `main` starts, and no function changes them after that. Their values
  are an assumption about the start of the program and not a part of the code.

  Checked claims: this module only has definitions.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.X86.Go Wide

/-- The variables have the values that the start of the program gives them. -/
structure ReadGlobals (G : Program) (S : Given) : Prop where
  /-- The errors `ErrShortBuffer`, `EOF` and `ErrUnexpectedEOF` of the package `io`
  can be read. -/
  errors_shown : Shown (reads G.p) 8 (0xf989a0#64, 48)
  /-- No function changes them. -/
  errors_own : Within S.I (0xf989a0#64, 48)
  /-- `EOF` is an error with a text. -/
  eof : readLE S.start 0xf989b0#64 8 = errorStringTable
  /-- So is `ErrUnexpectedEOF`. -/
  unexpected : readLE S.start 0xf989c0#64 8 = errorStringTable
  /-- The format of the message about a number that is longer than necessary. -/
  format_shown : Shown (reads G.p) 8 (0xf98c80#64, 16)
  /-- No function changes it. -/
  format_own : Within S.I (0xf98c80#64, 16)
  /-- It is a constant of the binary. -/
  format : readLE S.start 0xf98c80#64 8 = 0xae7da0#64
  /-- Its length. -/
  format_len : readLE S.start 0xf98c88#64 8 = 77#64
  /-- The error about a script buffer without room can be read. -/
  full_shown : Shown (reads G.p) 8 (0xf98c70#64, 16)
  /-- No function changes it. -/
  full_own : Within S.I (0xf98c70#64, 16)
  /-- It is an error with a text. -/
  full : readLE S.start 0xf98c70#64 8 = errorStringTable
  /-- The pointer to the local time zone. -/
  zone_shown : Shown (reads G.p) 8 (0xf97060#64, 8)
  /-- No function changes it. -/
  zone_own : Within S.I (0xf97060#64, 8)
  /-- It is a constant of the binary. -/
  zone : readLE S.start 0xf97060#64 8 = localZone
  /-- The error about a transaction with a flag and without a witness can be read. -/
  superfluous_shown : Shown (reads G.p) 8 (0xfb16c0#64, 16)
  /-- No function changes it. -/
  superfluous_own : Within S.I (0xfb16c0#64, 16)
  /-- It is an error about a message. -/
  superfluous : readLE S.start 0xfb16c0#64 8 = messageErrorTable

end BtcLean.Impl.ISA.X86.BtcdDecode
