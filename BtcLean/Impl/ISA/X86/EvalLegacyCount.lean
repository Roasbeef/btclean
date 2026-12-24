import BtcLean.Impl.ISA.X86.EvalLegacySave
import BtcLean.Impl.ISA.Core.VectorCount

/-!
  # The x86-64 SignatureHash vector counts

  The caller measures the pointer differences in bytes. The linked
  code shifts by three and multiplies by an inverse modulo 2^64.

  Checked claims:
  * The input expression yields the exact number of 104-byte records.
  * The output expression yields the exact number of 40-byte records.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- The exact input byte distance yields the count used at +102. -/
theorem inputCount {a b : Word} (gap : b.toNat = a.toNat + 104 * n) (small : n ≤ 2 ^ 15) :
    (b - a).sshiftRight 3 * 5675921253449092805 = word n :=
  Core.VectorCount.inputs gap small

/-- The exact output byte distance yields the count used at +162. -/
theorem outputCount {a b : Word} (gap : b.toNat = a.toNat + 40 * n) (small : n ≤ 2 ^ 17) :
    (b - a).sshiftRight 3 * 14757395258967641293 = word n :=
  Core.VectorCount.outputs gap small

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
