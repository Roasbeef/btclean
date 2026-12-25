import BtcLean.Impl.ISA.RV64.TreePathOpened

/-!
  # What verifyWitnessProgram needs for a Taproot script path on RV64

  Checked claims:
  * `TreeOpened.asked`: a new engine has all that the function needs for a witness with a
    script and a control block.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.RV64.Taproot (BuildTools TreeTools)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (stripAnnex)

/-- The engine at `vm` and the witness at `wit` for a call of verifyWitnessProgram with a
Taproot program. The key is `key`, and the witness ends with `script` and `control` and
may have an annex. The stack below the caller has `depth` bytes. -/
structure TreeAsked (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop) (m : Memory)
    (g vm wit : Word) (depth below e fee most more : Nat) (witness inputs : List (List UInt8))
    (key control script : List UInt8) : Prop where
  /-- The area covers the deepest call. -/
  deep : 8 ≤ e ∧ e + 904 ≤ depth
  /-- verifyWitnessProgram. -/
  program : Linked p I m (verify, btcdRV64VerifyWitnessProgram)
  /-- The code and the services for the Taproot data. -/
  build : BuildTools p lib H below I m e fee most
  /-- The code and the services for the commitment. -/
  tree : TreeTools p lib H I m e fee most
  /-- The processor flag that a byte comparison reads. -/
  vector : Constant p I m (vectorFlag, #[0])
  /-- The code and the tables for the opcodes of the script. -/
  leaf : LeafCode p lib H g I m more
  /-- The services keep the cache of type assertions valid. -/
  steady : SteadyCache p lib H
  /-- The engine is aligned. -/
  aligned : vm.toNat % 8 = 0
  /-- The policy flags for unknown leaf versions and OP_SUCCESS are off. -/
  policy : readLE m (vm + word 0) 4 &&& 0x60000 = 0
  /-- The Taproot rules are active. -/
  active : readLE m (vm + word 0) 4 &&& 65536 ≠ 0
  /-- The script version is zero. -/
  plain : readLE m (vm + 80) 2 = 0
  /-- The input is not marked as P2SH. -/
  unmarked : readLE m (vm + word 82) 1 = 0
  /-- The engine has the witness program. -/
  found : readLE m (vm + word 392) 8 ≠ 0 ∧ readLE m (vm + word 400) 8 = 32
  /-- Its version is one. -/
  version : readLE m (vm + word 384) 8 = 1
  /-- The bytes of the key are inputs. -/
  output : SliceAt (fun x => p.readable x ∧ I x) m (vm + 392) key
  /-- The key has 32 bytes. -/
  size : key.length = 32
  /-- The headers of the witness items can be read. -/
  rows : Span (fun x => p.readable x ∧ I x) wit (24 * witness.length)
  /-- They are aligned. -/
  rowsAligned : wit.toNat % 8 = 0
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

/-- A new engine has all that the function needs. -/
theorem TreeOpened.asked {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
    {m : Memory} {old g vm pair main data cap wit : Word} {depth below e fee most more i : Nat}
    {witness inputs : List (List UInt8)} {key control script : List UInt8}
    (h : TreeOpened p lib H I m old g vm pair main data cap wit depth below e fee most more i
      witness inputs key control script) :
    TreeAsked p lib H I m g vm wit depth below e fee most more witness inputs key control
      script :=
  { h with aligned := h.aligned.1 }

end BtcLean.Impl.ISA.RV64.WitnessTree
