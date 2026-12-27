import BtcLean.Impl.ISA.KeyPathWitness
import BtcLean.Impl.ISA.TapscriptGiven
import BtcLean.Impl.ISA.X86.KeyPathGiven
import BtcLean.Impl.ISA.X86.LoopSpend

/-!
  # The arguments of a key spend from the fields of the engine on x86-64

  The engine refers to the transaction, to the cached hashes, to the program
  and to the table of the spent outputs. verifyTaprootKeySpend gets its
  arguments from there.

  Checked claims:
  * If these objects hold the spend, then the arguments are valid for every
    signature and for every annex.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot (engineArgs)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (SpendGiven)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex? stripAnnex)

variable {p : Permissions} {vm prog wit cap : Word} {ctx : SpendContext}
  {key sig : List UInt8} {items : List Item} {room most : Nat} {I : Word → Prop} {m : Memory}
  {lib : Library} {H : GoHeap} {e fee : Nat} {sc : Word}

/-- The engine and the objects that it refers to hold a key spend. -/
theorem key_given (spend : SpendGiven p ctx vm I m 0 sc)
    (input : WitnessHeld p vm ctx.index prog key wit items room I m)
    (names : readLE m (vm + 384) 8 = 1 ∧ readLE m (vm + 392) 8 = prog ∧
      readLE m (vm + 400) 8 = word key.length ∧ readLE m (vm + 408) 8 = cap)
    (size : key.length = 32) (large : 32 ≤ cap.toNat ∧ cap.toNat < 2 ^ 63)
    (shape : stripAnnex (items.map Item.bytes).reverse = [sig])
    (null : ∀ x ∈ items, x.bytes ≠ [] → x.ptr ≠ 0) (short : sig.length ≤ most)
    (annex : ∀ a, annex? (items.map Item.bytes).reverse = some a →
      (Script.Sighash.serializeScriptCode a).length ≤ most)
    (all : ∀ kind, Taproot.Given p I m (engineArgs m vm kind) kind ctx.index ctx.spentOutputs
      most)
    (cache : SigCache.TapCache p lib H (e + 128) most fee I m sc) :
    KeyGiven p lib H e fee vm ctx prog wit key sig items room most I m := by
  have place : vm + 8 + 8 = vm + 16 := by rw [BitVec.add_assoc]; rfl
  have sigAt := input.witness.first shape
  refine ⟨input, ⟨names.2.1, names.2.2.1, names.1⟩, size, shape, {
    keyAt := by
      change SliceReg _ m (readLE m (vm + 392) 8) (readLE m (vm + 400) 8)
        (readLE m (vm + 408) 8) key
      rw [names.2.1, names.2.2.1, names.2.2.2]
      exact slice_held input.bytes.1 input.bytes.2 (size ▸ large)
    sigAt := ⟨sigAt.size, sigAt.room, sigAt.span, sigAt.bytes⟩
    short := ⟨by have := (all 0).most; omega, short⟩
    full := fun _ => by
      change readLE m (vm + 392) 8 ≠ 0
      rw [names.2.1]
      exact input.some.1
    cache := by
      change SigCache.TapCache p lib H (e + 128) most fee I m (readLE m (vm + 88) 8)
      rw [spend.cache]
      exact cache
    tx := spend.tx
    index := ⟨spend.index.1, by
      change _ < TxRead.count m (vm + 8 + 8)
      rw [place]
      exact spend.index.2⟩
    body := spend.body
    witnessAt := by
      change Taproot.WitnessLast _ m (TxRead.entry m (vm + 8 + 8) ctx.index) _
      rw [place]
      exact input.witness.last input.slice input.small null
    annex := annex
    given := fun kind _ _ => all kind }⟩

end BtcLean.Impl.ISA.X86.WitnessKeyPath
