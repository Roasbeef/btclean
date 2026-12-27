import BtcLean.Impl.ISA.TaprootSpent
import BtcLean.Impl.ISA.X86.TapPathCaller

/-!
  # The caller of btcd for a Taproot spend with signatures on x86-64

  Besides the facts for every Taproot output, a signature needs the cached hashes of the
  transaction and the output that the signed input spends. This holds for the key path and for
  the opcodes of a tapscript. All facts are about the memory before NewEngine runs, except for
  the answers of the runtime and of the fetcher.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTap

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Taproot (Hashed SpentAt)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex?)

/-- What the caller of a Taproot spend with signatures, the linked program, the runtime and the
fetcher provide until NewEngine returns. The witness is at `wit`, and the fetcher answers with the
output at `out`. The heap has `room` bytes left when NewEngine returns, and the services of
Execute accept messages of `most` bytes. -/
structure SignCaller (p : Permissions) (live I : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (a : StackArea) (room : Nat) (m : Memory) (r : Nat → Word) (f : Flags)
    (old fs ra n rows row itab obj method out wit : Word) (items : List Item) (wcap most : Nat)
    (key : List UInt8) {i count : Nat}
    (at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length)
    (flags : Script.Flags) (ctx : SpendContext) (sc : Word := 0) : Prop extends
    TapCaller p live I respond H a room m r f old fs ra n rows row itab obj method out wit items
      wcap key at_ flags ctx sc where
  /-- The services accept the length of the annex. -/
  annex : ∀ x, annex? (items.map Item.bytes).reverse = some x →
    (Script.Sighash.serializeScriptCode x).length ≤ most
  /-- The cached hashes of the transaction. -/
  cached : Hashed (Seen p I) m (r 10) ctx.tx.body ctx.spentOutputs
  /-- Each input spends one output. -/
  spent : ctx.spentOutputs.length = ctx.tx.body.inputs.val.length
  /-- The output at `out` is the one that the signed input spends. -/
  output : ∃ o, ctx.spentOutputs[i]? = some o ∧ SpentAt (Seen p I) m out o most

end BtcLean.Impl.ISA.X86.WitnessTap
