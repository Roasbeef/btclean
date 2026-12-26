import BtcLean.Impl.ISA.RV64.KeyPathLooked
import BtcLean.Impl.ISA.RV64.LeafCode
import BtcLean.Impl.ISA.RV64.TapOpened
import BtcLean.Impl.ISA.RV64.TaprootBuildRun
import BtcLean.Impl.ISA.RV64.TreeTools
import BtcLean.Impl.ISA.SliceAt

/-!
  # The state in which Execute gets a Taproot script path on RV64

  Checked claims:
  * The record names every premise of the run: the engine that NewEngine made
    for a locking script OP_1 and a key of 32 bytes, the code and the services,
    the transaction, and all items of the witness.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.RV64.Taproot (BuildTools TreeTools)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (Looked TapOpened)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (stripAnnex)

/-- The engine is ready for a Taproot script path. After the annex is removed
the last item is the control block, and the one before it the script. -/
structure TreeOpened (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop) (m : Memory)
    (old g vm pair main data cap wit : Word) (depth below e fee most more i : Nat)
    (witness inputs : List (List UInt8)) (key control script : List UInt8) : Prop extends
    TapOpened p lib H I m old g vm pair main data cap wit depth witness.length key where
  /-- The area covers the deepest call. -/
  deep : 8 ≤ e ∧ e + 904 ≤ depth
  /-- The code and the services for the Taproot data. -/
  build : BuildTools p lib H below I m e fee most
  /-- The code and the services for the commitment. -/
  tree : TreeTools p lib H I m e fee most
  /-- The processor flag that a byte comparison reads. -/
  vector : Constant p I m (vectorFlag, #[0])
  /-- The code and the tables for the opcodes of the script. -/
  leaf : LeafCode p lib H g I m more
  /-- The policy flags for unknown leaf versions and OP_SUCCESS are off. -/
  policy : readLE m (vm + word 0) 4 &&& 0x60000 = 0
  /-- The transaction with the witness. -/
  look : Looked p I vm wit i witness.length m
  /-- The bytes of the key are inputs. -/
  output : SliceAt (fun x => p.readable x ∧ I x) m (vm + 392) key
  /-- Every item of the witness is in memory. -/
  items : ∀ j (hj : j < witness.length),
    SliceAt (fun x => p.readable x ∧ I x) m (wit + word (24 * j)) witness[j]
  /-- Its capacity is a Go integer. -/
  sizes : ∀ j < witness.length, (readLE m (wit + word (24 * j) + 16) 8).toNat < 2 ^ 63
  /-- The parts of the witness. -/
  split : (stripAnnex witness).reverse = control :: script :: inputs
  /-- The script is shorter than 2 GiB. -/
  small : script.length < 2 ^ 31
  /-- The services accept these lengths. -/
  short : 64 ≤ most ∧ (Script.Sighash.serializeScriptCode script).length + 1 ≤ most

end BtcLean.Impl.ISA.RV64.WitnessTree
