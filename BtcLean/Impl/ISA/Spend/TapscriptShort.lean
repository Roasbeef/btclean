import BtcLean.Impl.ISA.Spend.LeafScriptRule

/-!
  # Tapscripts of at most 10,000 bytes

  A script path runs a tapscript only if the control block commits to it. Core x86-64 has a
  proof for tapscripts of at most 10,000 bytes, and this is the condition for a whole spend.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script.Taproot (stripAnnex)

/-- Every tapscript that the program commits to has at most 10,000 bytes. -/
def TapscriptShort (witness : List (List UInt8)) (program : List UInt8) : Prop :=
  ∀ items script control, stripAnnex witness = items ++ [script, control] →
    Tapscript program control script → script.length ≤ 10000

end BtcLean.Impl.ISA.Spend
