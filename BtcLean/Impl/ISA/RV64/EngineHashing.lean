import BtcLean.Impl.ISA.RV64.EngineLateTaproot
import BtcLean.Impl.ISA.RV64.EngineRuns

/-!
  # Where a new engine gets the hashes of the transaction on RV64

  btcd computes the hashes of a transaction with witness data once and passes them for every input.
  For a transaction without witness data its block validation passes nil. If an input of such a
  transaction spends a witness program, then NewEngine computes the hashes.

  Definitions:
  * `Hashing`: what the caller of NewEngine provides in one of these two cases.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Script (SpendContext)

/-- Where the engine gets the hashes of the transaction for a witness program. Either the caller
passes them, and it passes nil or a source of the spent outputs. For a Taproot output it passes a
source. Or the caller passes nil for the hashes and a fetcher that knows all spent outputs, and
NewEngine computes the hashes. A spend of a Taproot output with a witness then needs a signed input
with a regular outpoint. -/
def Hashing (p : Permissions) (lib : Library) (live I : Word → Prop)
    (respond : State → Option State) (rest : State → State → Prop) (H : GoHeap) (a : StackArea)
    (room : Nat) (m : Memory) (r : Nat → Word) (old script len cap : Word) (flags : Script.Flags)
    (sig pk : List UInt8) (ctx : SpendContext) (items : List Item)
    (cost inner fee need big spare : Nat) : Prop :=
  (∃ n rows row method out, HashCaller p I m r flags sig pk ctx.tx.body ∧
    Supplied p live respond rest old m r n rows row method out ∧
      (Taproots flags pk → r 9 ≠ 0 ∧ ∃ e call most more, TaprootCaller p lib live I respond H a room
        m r old script len cap n row method out ctx items cost inner fee need big spare e call most
        more ∧ TaprootLong p lib H items fee need big spare call more)) ∨
  ∃ e toll most method answer, HashesLate p lib live I respond H a room m r old script len cap
    ctx.spentOutputs e toll most method answer ∧
      (Taproots flags pk → items ≠ [] → ∃ e call most more, TaprootLate p lib H I m (r 27) (r 16)
        ctx items cost inner fee need big spare e call most more ∧
          TaprootLong p lib H items fee need big spare call more)

end BtcLean.Impl.ISA.RV64.NewEngine
