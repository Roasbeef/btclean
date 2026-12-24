import BtcLean.Impl.ISA.X86.WitnessHashFields

/-!
  # The live registers for the BIP143 preimage

  The preimage writes read their pointers from five callee-saved
  registers.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Service)

set_option maxRecDepth 65536

/-- The live registers when the first field is written. -/
structure Bank (g : Nat → Word) (sp tx script amt : Word) (i : Nat) : Prop where
  /-- RBX holds the script object. -/
  script : g 3 = script
  /-- RBP holds the hash context. -/
  ctx : g 5 = sp + ctxAt
  /-- R13 holds the amount pointer. -/
  amount : g 13 = amt
  /-- R14 holds the input index. -/
  index : g 14 = word i
  /-- R15 holds the transaction. -/
  tx : g 15 = tx

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
