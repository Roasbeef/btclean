import BtcLean.Impl.ISA.X86.Chain.Go.Runtime

/-!
  # The names of the script fields in btcd on x86-64

  The function readScriptBuf gets the name of the field for its error messages. The
  names are constants of the program. Their text is not important for the proofs.

  Checked claims: this module only has a definition.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.X86.Go Wide

/-- The names of the script fields are constants that the program can read. -/
structure FieldNames (G : Program) (S : Given) : Prop where
  /-- The name of a signature script. -/
  input : Within S.I (0xacbf96#64, 34)
  /-- The program can read it. -/
  input_shown : Shown (reads G.p) 1 (0xacbf96#64, 34)
  /-- The name of a public key script. -/
  output : Within S.I (0xace4fb#64, 36)
  /-- The program can read it. -/
  output_shown : Shown (reads G.p) 1 (0xace4fb#64, 36)
  /-- The name of a witness item. -/
  item : Within S.I (0xaba9e3#64, 19)
  /-- The program can read it. -/
  item_shown : Shown (reads G.p) 1 (0xaba9e3#64, 19)

end BtcLean.Impl.ISA.X86.BtcdDecode
