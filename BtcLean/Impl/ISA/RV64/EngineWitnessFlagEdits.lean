import BtcLean.Impl.ISA.RV64.EngineWitnessFlagClone
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningBlankExit
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningProgress
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningPreimage
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningSequenceExit
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningState

/-!
  # The selected transaction edits on RV64

  The clone receives the selected input script. All three mode tests
  use the original trailing byte, including the ANYONECANPAY bit.

  Checked claims:
  * The checked edit loops finish on the same returned clone.
  * The live bytes and method give the independent signing preimage.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash
open BtcLean.Script

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

variable {y z w : State} {first second third fourth : Memory}

/-- The script, output and sequence edits run on the returned clone.
The resulting memory represents the independent signing preimage. -/
structure Edited (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token) (method : UInt8)
    (u z w : State) : Prop where
  /-- All intervening loops and mode choices execute under the real buffer permissions. -/
  path : let ptr := u.regs 10
    let len := (keyHashCode hash signature.data).length
    ∃ space : TxCopy.Buffers permissions tx.body, ∃ c d e g h k l r,
      RV64.CheckedTrace permissions z c ∧ SigningCursor tx.body i ptr len z 0 c ∧
      RV64.CheckedTrace space.outputs.grant c d ∧
      SigningCursor tx.body i ptr len z tx.body.inputs.val.length d ∧
      RV64.CheckedTrace permissions d e ∧ e.pc = btcdRV64CalcSignatureHashBase + 360 ∧
      e.regs = d.regs ∧ e.mem = d.mem ∧ RV64.CheckedTrace permissions e g ∧
      ModePoint tx.body i method g ∧ SigningState tx.body i method ptr len z 0 0 g ∧
      RV64.CheckedTrace space.outputs.grant g h ∧ RV64.CheckedTrace permissions h k ∧
      SigningState tx.body i method ptr len z 0 (TxCopy.blankCount i method.toUInt32) k ∧
      SigningSequenceChoice tx.body method k ∧
      RV64.CheckedTrace space.outputs.grant k l ∧ RV64.CheckedTrace permissions l r ∧
      SigningState tx.body i method ptr len z
        (TxCopy.sequenceCount method.toUInt32 tx.body.inputs.val.length)
        (TxCopy.blankCount i method.toUInt32) r ∧
      r.pc = btcdRV64CalcSignatureHashBase + 414 ∧ RV64.CheckedTrace permissions r w
  /-- The measured mode and script length survive through the selected input slice. -/
  ready : SigningReady tx.body i method (u.regs 10) (keyHashCode hash signature.data).length z w
  /-- The modified body, method word and specified digest are for this exact transaction. -/
  preimage : SigningPreimage tx i hash signature.data method w.mem

/-- Every regular signing mode edits the selected clone and produces
the signing preimage specified by the original transaction. -/
theorem Cloned.edit
    (copied : Cloned tx i hash signature method u a b y z first second third fourth)
    (f : Filtered tx i hash signature method u v t a b)
    (caller : ConstructorCaller m tx.body i input sig (payToPubKeyHashScript hash) segments)
    (site : LegacyHashAt m tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 116)
    (size : hash.length = 20)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ∃ w, Edited tx i hash signature method u z w := by
  have entry := f.entry
  have copy := copied.copy
  obtain ⟨c, run, init⟩ := copy.cursor entry
  obtain ⟨d, path, full⟩ := init.complete entry copy caller.loader.valid
  obtain ⟨e, step, pc, regs, mem⟩ := full.exit entry copy
  obtain ⟨g, mode, choice, work⟩ := full.mode entry copy pc regs mem regular
  obtain ⟨h, k, blanks, advance, edited, test⟩ := work.blanked entry copy regular choice
  obtain ⟨l, r, walk, stop, done, pos⟩ := edited.sequences entry copy test
  obtain ⟨w, last, ready⟩ := done.ready entry copy pos
  have pre := ready.preimageOfLayout site cut f.exit entry copy caller.loader.selected
    caller.loader.script (signingLayout caller) size regular
  exact ⟨w, ⟨entry.space, c, d, e, g, h, k, l, r, run, init, path, full, step, pc, regs,
    mem, mode, choice, work, blanks, advance, edited, test, walk, stop, done, pos, last⟩,
    ready, pre⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
