import BtcLean.Impl.ISA.X86.EngineWitnessFlagClone
import BtcLean.Impl.ISA.X86.EngineWitnessSigningBlankExit
import BtcLean.Impl.ISA.X86.EngineWitnessSigningProgress
import BtcLean.Impl.ISA.X86.EngineWitnessSigningPreimage
import BtcLean.Impl.ISA.X86.EngineWitnessSigningSequenceExit
import BtcLean.Impl.ISA.X86.EngineWitnessSigningMode
import BtcLean.Impl.ISA.X86.EngineWitnessSigningSlice

/-!
  # The selected transaction edits on x86-64

  The clone receives the selected input script. All three mode tests
  use the original trailing byte, including the ANYONECANPAY bit.

  Checked claims:
  * The checked edit loops finish on the same returned clone.
  * The live bytes and method give the independent signing preimage.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside interval)
open X86.NewEngine X86.Execute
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
  path : let ptr := u.regs 0
    let len := (keyHashCode hash signature.data).length
    ∃ space : TxCopy.Buffers permissions tx.body, ∃ c d e g h k l r,
      X86.CheckedTrace permissions z c ∧ SigningCursor tx.body i ptr len z 0 c ∧
      X86.CheckedTrace space.outputs.grant c d ∧
      SigningCursor tx.body i ptr len z tx.body.inputs.val.length d ∧
      X86.CheckedTrace permissions d e ∧ e.pc = btcdAMD64CalcSignatureHashBase + 443 ∧
      e.regs = d.regs ∧ e.fsBase = d.fsBase ∧ e.mem = d.mem ∧
      X86.CheckedTrace permissions e g ∧
      SigningWork tx.body i method ptr len z 0 0 g ∧ SigningChoice tx.body method g ∧
      X86.CheckedTrace space.outputs.grant g h ∧ X86.CheckedTrace permissions h k ∧
      SigningWork tx.body i method ptr len z 0 (TxCopy.blankCount i method.toUInt32) k ∧
      SigningSequenceChoice tx.body method k ∧
      X86.CheckedTrace space.outputs.grant k l ∧ X86.CheckedTrace permissions l r ∧
      SigningWork tx.body i method ptr len z
        (TxCopy.sequenceCount method.toUInt32 tx.body.inputs.val.length)
        (TxCopy.blankCount i method.toUInt32) r ∧
      r.pc = btcdAMD64CalcSignatureHashBase + 521 ∧ X86.CheckedTrace permissions r w
  /-- The measured mode and script length survive through the selected input slice. -/
  ready : SigningReady tx.body i method (u.regs 0) (keyHashCode hash signature.data).length z w
  /-- The modified body, method word and specified digest are for this exact transaction. -/
  preimage : SigningPreimage tx i hash signature.data method w.mem

/-- Every regular signing mode edits the selected clone and produces
the signing preimage specified by the original transaction. -/
theorem Cloned.edit
    (copied : Cloned tx i hash signature method u a b y z first second third fourth)
    (f : Filtered tx i hash signature method u v t a b)
    (size : hash.length = 20)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ∃ w, Edited tx i hash signature method u z w := by
  have entry := f.entry
  have copy := copied.copy
  have start := f.request
  obtain ⟨c, run, init⟩ := copied.returned.cursor entry start copy
  obtain ⟨d, path, full⟩ := init.complete entry start copy
  obtain ⟨e, step, pc, regs, fs, mem⟩ := full.exit entry start copy
  obtain ⟨g, mode, work, choice⟩ := full.mode entry start copy regular pc regs fs mem
  obtain ⟨h, k, blanks, advance, edited, test⟩ := work.blanked entry start copy regular choice
  obtain ⟨l, r, walk, stop, done, pos⟩ := edited.sequences entry start copy test
  obtain ⟨w, last, ready⟩ := done.ready entry start copy pos
  have pre := ready.preimage copy copied.bodyAt size regular
  exact ⟨w, ⟨entry.space, c, d, e, g, h, k, l, r, run, init, path, full, step, pc, regs, fs,
    mem, mode, work, choice, blanks, advance, edited, test, walk, stop, done, pos, last⟩,
    ready, pre⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
