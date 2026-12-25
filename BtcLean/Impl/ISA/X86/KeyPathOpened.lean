import BtcLean.Impl.ISA.KeyPathWitness
import BtcLean.Impl.ISA.TaprootSpent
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
open BtcLean.Impl.ISA.Taproot (Hashed SpentAt given_all)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (SpendGiven)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex? stripAnnex)

variable {p : Permissions} {vm prog wit cap prevs count at_ : Word} {ctx : SpendContext}
  {key sig : List UInt8} {items : List Item} {room most : Nat} {I : Word → Prop} {m : Memory}
  {out : TxOut}

/-- The engine and the objects that it refers to hold a key spend. -/
theorem key_given (spend : SpendGiven p ctx vm I m)
    (input : WitnessInput p vm ctx.index prog key wit items room I m)
    (names : readLE m (vm + 384) 8 = 1 ∧ readLE m (vm + 392) 8 = prog ∧
      readLE m (vm + 400) 8 = word key.length ∧ readLE m (vm + 408) 8 = cap)
    (size : key.length = 32) (large : 32 ≤ cap.toNat)
    (shape : stripAnnex (items.map Item.bytes).reverse = [sig])
    (null : ∀ x ∈ items, x.bytes ≠ [] → x.ptr ≠ 0) (short : sig.length ≤ most)
    (annex : ∀ a, annex? (items.map Item.bytes).reverse = some a →
      (Script.Sighash.serializeScriptCode a).length ≤ most)
    (cached : Hashed (Seen p I) m (readLE m (vm + 96) 8) ctx.tx.body ctx.spentOutputs)
    (spent : ctx.spentOutputs.length = TxRead.count m (vm + 16))
    (table : readLE m (vm + 104) 8 = prevs ∧ readLE m (vm + 112) 8 = count)
    (inside : ctx.index < count.toNat ∧ count.toNat < 2 ^ 63) (even : prevs.toNat % 8 = 0)
    (cell : Span (Seen p I) (prevs + word (8 * ctx.index)) 8)
    (entry : readLE m (prevs + word (8 * ctx.index)) 8 = at_)
    (prev : SpentAt (Seen p I) m at_ out most) (own : ctx.spentOutputs[ctx.index]? = some out) :
    KeyGiven p vm ctx prog wit key sig items room most I m := by
  have place : vm + 8 + 8 = vm + 16 := by rw [BitVec.add_assoc]; rfl
  have sigAt := input.witness.first shape
  refine ⟨input, ⟨names.2.1, names.2.2.1, names.1⟩, size, shape, {
    keyAt := by
      change SliceReg _ m (readLE m (vm + 392) 8) (readLE m (vm + 400) 8)
        (readLE m (vm + 408) 8) key
      rw [names.2.1, names.2.2.1, names.2.2.2]
      exact slice_held input.bytes.1 input.bytes.2 (size ▸ large)
    sigAt := ⟨sigAt.size, sigAt.room, sigAt.span, sigAt.bytes⟩
    short := ⟨by have := prev.short; omega, short⟩
    full := fun _ => by
      change readLE m (vm + 392) 8 ≠ 0
      rw [names.2.1]
      exact input.some.1
    cache := spend.cache
    tx := spend.tx
    index := ⟨spend.index.1, by
      change _ < TxRead.count m (vm + 8 + 8)
      rw [place]
      exact spend.index.2⟩
    body := spend.body
    witnessAt := by
      change Taproot.WitnessLast _ m (TxRead.entry m (vm + 8 + 8) ctx.index) _
      rw [place]
      exact input.witness.last input.slice input.few null
    annex := annex
    given := fun kind _ _ => ?_ }⟩
  have all := given_all (tx := vm + 8) (hashes := readLE m (vm + 96) 8) kind spend.tx spend.lined
    spend.sized (by rw [place]; exact spend.index.2) (by rw [place]; exact spent)
    (spend.body ▸ cached) inside even cell entry prev own
  rw [← spend.index.1, ← table.1, ← table.2] at all
  exact all

end BtcLean.Impl.ISA.X86.WitnessKeyPath
