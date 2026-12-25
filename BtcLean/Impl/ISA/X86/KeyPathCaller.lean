import BtcLean.Impl.ISA.KeyPathWitness
import BtcLean.Impl.ISA.X86.SignCaller

/-!
  # The caller of btcd's NewEngine and Execute for a key spend on x86-64

  Besides the facts for every Taproot spend with signatures, the witness of a
  key spend has only the signature and possibly an annex. All facts are about
  the memory before NewEngine runs, except for the answers of the runtime and of
  the fetcher.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.WitnessTap (SignCaller)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (stripAnnex)

/-- What the caller of a key spend, the linked program, the runtime and the fetcher provide until
NewEngine returns. The witness is at `wit`, and the fetcher answers with the output at `out`. The
heap has `room` bytes left when NewEngine returns, and the services of Execute accept messages of
`most` bytes. -/
structure KeyCaller (p : Permissions) (live I : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (a : StackArea) (room : Nat) (m : Memory) (r : Nat → Word) (f : Flags)
    (old fs ra n rows row itab obj method out wit : Word) (items : List Item) (wcap most : Nat)
    (key sig : List UInt8) {i count : Nat}
    (at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length)
    (flags : Script.Flags) (ctx : SpendContext) : Prop extends
    SignCaller p live I respond H a room m r f old fs ra n rows row itab obj method out wit items
      wcap most key at_ flags ctx where
  /-- The witness is the signature, or the signature and an annex. -/
  shape : stripAnnex (items.map Item.bytes).reverse = [sig]
  /-- The services accept the length of the signature. -/
  length : sig.length ≤ most

end BtcLean.Impl.ISA.X86.WitnessKeyPath
