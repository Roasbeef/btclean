import BtcLean.Impl.ISA.X86.KeyPathGiven
import BtcLean.Impl.ISA.X86.KeyPathRun
import BtcLean.Impl.ISA.X86.TapPathCheck
import BtcLean.Impl.ISA.X86.TaprootBuildSteady

/-!
  # The verdict for a key spend on x86-64

  Checked claims:
  * For a witness for the key path every later call of verifyWitnessProgram
    returns nil exactly if Script accepts the signature.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot (BuildTools spend)
open BtcLean.Impl.ISA.X86.WitnessTap (Decides)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex?)

set_option maxRecDepth 32768

/-- Script accepts the signature of the witness. -/
abbrev Signed (ctx : SpendContext) (items : List Item) (key sig : List UInt8) : Prop :=
  ctx.checkSchnorrSignature (annex? (items.map Item.bytes).reverse) none sig key = .ok ()

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {m : Memory}
  {vm prog wit : Word} {ctx : SpendContext} {key sig : List UInt8} {items : List Item}
  {room need low deep e fee most : Nat}

/-- Every later call returns nil exactly if Script accepts the signature. -/
theorem KeyGiven.decides (h : KeyGiven p lib H e fee vm ctx prog wit key sig items room most I m)
    (fixed : Span I vm 128) (active : readLE m vm 4 &&& 65536 ≠ 0)
    (plain : readLE m (vm + 82) 1 = 0)
    (code : Linked p I m (verify, btcdAMD64VerifyWitnessProgram))
    (spendCode : Linked p I m (spend, btcdAMD64VerifyTaprootKeySpend))
    (tools : BuildTools p lib H deep I m e fee most)
    (cached : ∀ heap, low ≤ H.room heap → writerAssert.Cached p H heap)
    (stack : 16 ≤ e ∧ e + 1104 ≤ need) :
    Decides p lib H vm wit need items.length room low
      (keyCost H fee (annex? (items.map Item.bytes).reverse)) (Signed ctx items key sig) I m := by
  intro J d first s same words enter depth own entry some_ left
  have input := h.input.steady same
  have low1 (off n : Nat) (fits : off + n ≤ 128) :
      readLE s.mem (vm + word off) n = readLE m (vm + word off) n :=
    Taproot.read_kept (fun x mem => (same x mem).2) (fixed.field off n fits)
  have flags := low1 0 4 (by decide)
  rw [show vm + word 0 = vm from BitVec.add_zero _] at flags
  have some' : (items.map Item.bytes).reverse.length = items.length := by simp
  have args := h.moved fixed (fun x mem => (same x mem).2) (fun x mem => .inl (same x mem).1)
    (J := RV64.WitnessKeyPath.Wide J vm) fun off one => words off (.inr one)
  refine (keyRun (prog := prog) (cap := word room) enter (code.steady same) (spendCode.steady same)
    (tools.steady same) (cached _ some_) own ⟨stack.1, by omega⟩
    ⟨entry.1, entry.2.1, by rw [entry.2.2.1, some'], entry.2.2.2⟩
    ⟨(words 392 (by decide)).trans h.names.1, (words 400 (by decide)).trans
      (h.names.2.1.trans (by rw [h.size]; rfl))⟩ input.some.1
    ((words 384 (by decide)).trans h.names.2.2) ((low1 82 1 (by decide)).trans plain)
    (by rw [flags]; exact active) (by rw [some']; exact input.witness.table)
    (by rw [some']; exact h.sizes) args rfl
    (by
      rw [show vm + 8 + 8 = vm + 16 by rw [BitVec.add_assoc]; rfl]
      have slice := input.slice.1
      rwa [show ∀ x : Word, x + 0 = x from BitVec.add_zero] at slice) left).mono
    fun _ ⟨back, effect, _, passed⟩ => .passed back effect passed

end BtcLean.Impl.ISA.X86.WitnessKeyPath
