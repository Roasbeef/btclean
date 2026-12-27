import BtcLean.Impl.ISA.RV64.EngineProgramCaller
import BtcLean.Impl.ISA.RV64.KeyPathRun
import BtcLean.Impl.ISA.RV64.LeafCode
import BtcLean.Impl.ISA.RV64.LongSupplies
import BtcLean.Impl.ISA.RV64.LoopTapSpend
import BtcLean.Impl.ISA.RV64.SteadyCache
import BtcLean.Impl.ISA.RV64.TapscriptCalls
import BtcLean.Impl.ISA.RV64.TreeTools

/-!
  # The code and the services for a Taproot spend on RV64

  Execute checks the witness of a Taproot output. These premises do not depend on the place where
  the engine gets the hashes of the transaction and the table of spent outputs.

  Definitions:
  * `TaprootTools`: the code, the services, the stack and the heap for the check.
  * `taprootBudget` and `tapReserve`: the heap that the check takes.
  * `TaprootLong`: the extra heap for a tapscript that starts with more than 1,000 items.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.RV64.Taproot (BuildTools TreeTools checkCost)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (keyCost)
open BtcLean.Impl.ISA.RV64.WitnessTree (LeafCode)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (witnessSerializedSize)
open BtcLean.Script.Sighash (serializeScriptCode)
open BtcLean.Script.Taproot (annex? stripAnnex)

/-- The heap for a Taproot spend. A step of the loop takes at most `fee`, a service at most
`call`, the errors of a tapscript at most `more`, and a copy of the stack at most `big`. -/
def taprootBudget (H : GoHeap) (fee call more big : Nat) (witness : List (List UInt8)) : Nat :=
  match (stripAnnex witness).reverse with
  | [] => 4 * H.charge 24
  | [_] => 3 * H.charge 24 + keyCost H call (annex? witness)
  | control :: script :: _ => script.length * fee + 3 * H.charge 24 + (3 * H.charge 24 +
      leafPrice H call more control + (WitnessKeyHash.payCost H + (H.charge 96 + H.charge 24 +
        big + H.charge 24)))

/-- What a tapscript reserves in addition: `grow` for each word of the longest array of the open
conditionals, and `sign` for each signature check that the budget allows. -/
def tapReserve (grow sign : Nat) (witness : List (List UInt8)) : Nat :=
  match (stripAnnex witness).reverse with
  | _ :: script :: _ => grow * (2 * script.length + 1024) +
      sign * ((witnessSerializedSize witness + 50) / 50 + 1)
  | _ => 0

/-- If a tapscript starts with more than 1,000 items, then the runtime can move the table of the
main stack, and there is heap for the longer tables. -/
def TaprootLong (p : Permissions) (lib : Library) (H : GoHeap) (items : List Item)
    (fee need big spare call more : Nat) : Prop :=
  1000 < items.length → ∃ d rate, LongSupplies p lib H need d rate items.length ∧
    taprootBudget H fee call more big (items.map Item.bytes).reverse + 3 * items.length * rate ≤
      spare

/-- What Execute needs for the check of a Taproot output with the witness `items`. The inputs `I`
have their values in the memory `m`, the goroutine is at `g`, and the signature cache is at `sc`. A
call of the runtime or of a package may use `e` bytes of the stack and takes at most `call` from the
heap, and it accepts lengths up to `most`. -/
structure TaprootTools (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (m : Memory) (g sc : Word) (items : List Item)
    (cost inner fee need big spare e call most more : Nat) : Prop where
  /-- verifyTaprootKeySpend. -/
  spends : Linked p I m (Taproot.spend, btcdRV64VerifyTaprootKeySpend)
  /-- The code and the services for the Taproot data and a signature. -/
  build : BuildTools p lib H e I m e call most
  /-- The code that checks a signature in a tapscript. -/
  texts : ∀ t ∈ [Taproot.makerText, Taproot.dispatchText, Taproot.scriptText, Taproot.annexed true,
    (btcdRV64ScriptPathWithVersionBase, btcdRV64ScriptPathWithVersion)], Linked p I m t
  /-- The code and the services for the commitment to a tapscript. -/
  tree : TreeTools p lib H I m e call most
  /-- The processor flag that a byte comparison reads. -/
  vector : Constant p I m (vectorFlag, #[0])
  /-- The code and the tables that look for an OP_SUCCESS opcode. -/
  leaf : LeafCode p lib H g I m more
  /-- The services keep the cache of type assertions valid. -/
  steady : SteadyCache p lib H
  /-- Every memory with room for an error has a valid cache of type assertions. -/
  cached : ∀ heap, H.charge 24 ≤ H.room heap → writerAssert.Cached p H heap
  /-- The BIP340 check allows the signature cache. -/
  cache : SigCache.TapCache p lib H e most call (Seen p I) m sc
  /-- Address zero cannot be read. -/
  null : ¬p.readable 0
  /-- The stack bound of the goroutine is an input. -/
  bound : Span I (g + 16) 8
  /-- The services accept every item of the stack and of the witness. -/
  short : 520 ≤ most ∧ ∀ x ∈ items, (serializeScriptCode x.bytes).length + 1 ≤ most
  /-- The items and the budget for signatures have 31-bit sizes. -/
  small : (∀ x ∈ items, x.bytes.length < 2 ^ 31) ∧
    witnessSerializedSize (items.map Item.bytes).reverse + 50 < 2 ^ 31
  /-- The stack for the signature check of a tapscript. -/
  stack : 8 ≤ e ∧ e + 1848 ≤ need
  /-- The heap. A tapscript reserves `grow` for each new word of its open conditionals and `sign`
  for each signature check. The fee and the reserve pay for each opcode. -/
  heap : ∃ grow sign, (∀ x ∈ items, LoopFees H x.bytes.length grow cost inner fee) ∧
    (∀ ext, let turn := checkCost H call ext (annex? (items.map Item.bytes).reverse)
      turn + H.charge 1 ≤ inner + sign ∧ H.charge 24 + turn + H.charge 9 ≤ inner + sign) ∧
    taprootBudget H fee call more big (items.map Item.bytes).reverse +
      tapReserve grow sign (items.map Item.bytes).reverse ≤ spare

end BtcLean.Impl.ISA.RV64.NewEngine
