import BtcLean.Impl.ISA.RV64.KeyPathTurn
import BtcLean.Impl.ISA.RV64.TapExecute

/-!
  # Execute of btcd for a Taproot key spend on RV64

  Checked claims:
  * From the public entry of Execute, every run returns to the caller, and all
    inputs keep their values.
  * The error is nil exactly if checkSchnorrSignature of Script accepts the
    signature under the output key.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Tools Ended endRun firstRun)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex?)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {m before : Memory}
  {old g vm pair main ra data cap wit : Word} {depth below e fee most cost : Nat} {t : State}
  {ctx : SpendContext} {witness : List (List UInt8)} {key sig : List UInt8}

/-- The rule for the key spend. -/
def Accepts (ctx : SpendContext) (witness : List (List UInt8)) (key sig : List UInt8) : Prop :=
  ctx.checkSchnorrSignature (annex? witness) none sig key = .ok ()

/-- Execute returns the verdict of the key spend. -/
theorem keyExecute (h : KeyOpened p lib H I m old g vm pair main data cap wit depth below e fee most
      ctx witness key sig) (even : ra &&& ~~~1 = ra)
    (space : H.charge 9 + H.charge 24 + keyCost H fee (annex? witness) ≤ H.room m)
    (pc : t.pc = btcdRV64ExecuteBase) (link : t.regs 1 = ra) (top : t.regs 2 = old + 200)
    (thread : t.regs 27 = g) (ptr : t.regs 10 = vm) (mem : t.mem = m) :
    Served p lib (Leaves I m old g ra (Accepts ctx witness key sig)) t := by
  have look : Looked p I vm wit ctx.index witness.length m :=
    ⟨h.args.tx, h.args.lined, h.args.index, h.args.witnessAt.count, h.table⟩
  refine tapExecute h.toTapOpened even space look pc link top thread ptr mem fun s call => ?_
  exact keyCalled h call

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
