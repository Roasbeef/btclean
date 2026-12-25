import BtcLean.Impl.ISA.RV64.TapBase
import BtcLean.Impl.ISA.RV64.TreePathTurn

/-!
  # The premises of a Taproot script path on btcd for RV64

  A caller runs NewEngine and then Execute. This record adds the parts of a
  script path to the common premises of a Taproot spend. The witness can have
  any number of items.

  Checked claims:
  * The module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.RV64.Taproot (BuildTools TreeTools)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (TapBase)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (stripAnnex)

/-- The premises of a call of NewEngine and Execute for a Taproot script path.
The heap parameter `more` bounds an error of the tokenizer. -/
structure TreeBase (p : Permissions) (live I : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (depth below e fee most more : Nat) (m : Memory) (r : Nat → Word)
    (old ra wit : Word) {i count : Nat}
    (at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (flags : Script.Flags) (witness rest : List (List UInt8))
    (key control tapscript : List UInt8) : Prop extends
    TapBase p live I respond H depth witness.length m r old ra wit at_ flags key where
  /-- The stack area covers the deepest calls. -/
  deep : 8 ≤ e ∧ e + 904 ≤ depth
  /-- The code and the services for the Taproot data. -/
  build : BuildTools p (Responds respond) H below I m e fee most
  /-- The code and the services for the commitment. -/
  tree : TreeTools p (Responds respond) H I m e fee most
  /-- The processor flag that a byte comparison reads. -/
  vector : Constant p I m (vectorFlag, #[0])
  /-- The code and the tables for the opcodes of the script. -/
  leaf : LeafCode p (Responds respond) H (r 27) I m more
  /-- The program can read the locking script. -/
  locks : Span p.readable (r 10) 34
  /-- The transaction is an input. -/
  tx : TxRead.Spans (fun x => p.readable x ∧ I x) m (r 13)
  /-- Its parts are aligned. -/
  lined : TxRead.Aligned m (r 13)
  /-- The index names an input. -/
  index : r 14 = word i ∧ i < TxRead.count m (r 13 + 8)
  /-- The witness of this input has these items. -/
  table : readLE m (TxRead.entry m (r 13 + 8) i + 72) 8 = word witness.length ∧
    readLE m (TxRead.entry m (r 13 + 8) i + 64) 8 = wit
  /-- Every item of the witness is in memory. -/
  items : ∀ j (hj : j < witness.length),
    SliceAt (fun x => p.readable x ∧ I x) m (wit + word (24 * j)) witness[j]
  /-- Its capacity is a Go integer. -/
  sizes : ∀ j < witness.length, (readLE m (wit + word (24 * j) + 16) 8).toNat < 2 ^ 63
  /-- The parts of the witness. -/
  split : (stripAnnex witness).reverse = control :: tapscript :: rest
  /-- The tapscript is shorter than 2 GiB. -/
  small : tapscript.length < 2 ^ 31
  /-- The services accept these lengths. -/
  short : 64 ≤ most ∧ (Script.Sighash.serializeScriptCode tapscript).length + 1 ≤ most

end BtcLean.Impl.ISA.RV64.WitnessTree
