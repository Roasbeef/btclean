import BtcLean.Impl.ISA.RV64.WitnessHashFields

/-!
  # The live registers for the BIP143 preimage

  The preimage writes read their pointers from eight callee-saved
  registers.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Service library saved)

set_option maxRecDepth 65536

/-- The live registers when the first field is written. -/
structure Bank (g : Nat → Word) (sp tx script amt : Word) (i : Nat) : Prop where
  /-- S0 holds the script object. -/
  script : g 8 = script
  /-- S1 holds the input index. -/
  index : g 9 = word i
  /-- S2 holds the hash context. -/
  ctx : g 18 = sp + ctxAt
  /-- S3 holds the amount pointer. -/
  amount : g 19 = amt
  /-- S4 holds the slot of the outpoint hash. -/
  prevouts : g 20 = sp + 176#64
  /-- S5 holds the transaction. -/
  tx : g 21 = tx
  /-- S6 holds the slot of the output hash. -/
  outputs : g 22 = sp + 240#64
  /-- S7 holds the slot of the sequence hash. -/
  sequences : g 23 = sp + 208#64

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
