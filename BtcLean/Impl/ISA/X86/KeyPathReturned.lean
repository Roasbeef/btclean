import BtcLean.Impl.ISA.X86.KeyPathCaller
import BtcLean.Impl.ISA.X86.KeyPathOpened
import BtcLean.Impl.ISA.X86.SignReturned

/-!
  # The engine that NewEngine returns for a key spend on x86-64

  Checked claims:
  * This engine holds the key spend: the program, the witness, the hashes of the
    transaction and the table with the spent output.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.Loop (taken taken_covers)
open BtcLean.Impl.ISA.X86.WitnessTap (SignInputs TapReturned)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex? stripAnnex)

variable {p : Permissions} {live I J : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {room : Nat} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra wit vm pair main alt x : Word} {items : List Item} {o : Word × Word}
  {wcap most : Nat} {key sig : List UInt8} {i count : Nat}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
  {flags : Script.Flags} {ctx : SpendContext} {s : State}

/-- The returned engine holds the key spend. -/
theorem key_returned
    (h : TapReturned p live I J respond H a room m r f old fs ra wit items wcap key at_ flags ctx vm
      pair main alt x o s) (sign : SignInputs p J s.mem ctx x o most)
    (shape : stripAnnex (items.map Item.bytes).reverse = [sig]) (length : sig.length ≤ most)
    (annex : ∀ y, annex? (items.map Item.bytes).reverse = some y →
      (Script.Sighash.serializeScriptCode y).length ≤ most) :
    KeyGiven p vm ctx (r 0 + 2) wit key sig items wcap most (taken vm pair J) s.mem := by
  have opened := h.opened (taken_covers h.wide)
  have sign := sign.kept (K := taken vm pair J) fun y mem => ⟨.inl mem, rfl⟩
  exact key_given (cap := r 1 + -2) opened.spend opened.input opened.names h.program opened.large
    shape h.present length annex (sign.args h.rested opened)

end BtcLean.Impl.ISA.X86.WitnessKeyPath
