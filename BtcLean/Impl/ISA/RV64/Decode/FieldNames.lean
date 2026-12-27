import BtcLean.Impl.ISA.RV64.Chain.Go.Given

/-!
  # The names of the script fields in btcd

  The function readScriptBuf gets the name of the field for its error messages. The
  names are constants of the program. Their text is not important for the proofs.

  Checked claims: this module only has a definition.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.ISA.Symbolic
open Go

/-- The names of the script fields are constants that the program can read. -/
structure FieldNames (G : Program) (S : Given) : Prop where
  /-- The name of a signature script. -/
  input : Within S.I (0x5a46fd#64, 34)
  /-- The program can read it. -/
  input_shown : Shown G.p.readable 1 (0x5a46fd#64, 34)
  /-- The name of a public key script. -/
  output : Within S.I (0x5a6c62#64, 36)
  /-- The program can read it. -/
  output_shown : Shown G.p.readable 1 (0x5a6c62#64, 36)
  /-- The name of a witness item. -/
  item : Within S.I (0x5931f1#64, 19)
  /-- The program can read it. -/
  item_shown : Shown G.p.readable 1 (0x5931f1#64, 19)

end BtcLean.Impl.ISA.RV64.Decode
