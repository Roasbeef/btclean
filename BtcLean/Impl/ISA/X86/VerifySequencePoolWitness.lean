import BtcLean.Impl.ISA.X86.VerifySequencePoolWitnessMemory

/-!
  # The WITNESS and P2SH caller on x86-64 Core

  A legal nonempty push sequence cannot match either template. The
  verifier observes only whether the supplied witness is empty.
  Neither the exact witness count nor its payload bytes are needed.

  Checked claims:
  * Both witness cursors remain protected and recover the emptiness bit.
  * The ordinary and first-excess inputs share a concrete service, memory
    and flag word.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequenceWitness (install cursors flags apart)
open VerifyWitness (sp low)
open Verify.SequencePool (permissions live respond move data)

set_option maxRecDepth 32768

variable {bytes : List UInt8} {empty : Bool}

variable {tokens : List Script.Token}

/-- At the non-null witness pointer, the two protected operands
of the verifier's comparison give the selected emptiness bit. -/
theorem vector :
    Protected live low sp (registers 9) (selected 0 registers) 16 ∧
    WitnessView permissions (memory bytes empty) (selected 0 registers) empty := by
  change Protected live low sp (registers 9) 0x4900 16 ∧
    WitnessView permissions (memory bytes empty) 0x4900 empty
  exact ⟨⟨held (by decide), RV64.EngineWitness.separate (by decide) (by decide) (by decide),
      RV64.EngineWitness.separate (by decide) (by decide) (by decide),
      fun _ => RV64.EngineWitness.separate (by decide) (by decide) (by decide)⟩,
    readable (by decide), (cursors _ _).2⟩

/-- The caller represents the two enabled flags and supplies both
template checks, sized delete and the witness comparison. -/
theorem suffix (small : bytes.length ≤ 10000) (items : List (List UInt8)) :
    Suffix permissions live live (memory bytes items.isEmpty) 0 sp low 0x6000
      registers flags items := by
  have h := SequencePool.suffix small items
  have same := Core.SequenceWitness.frame (SequencePool.memory bytes) items.isEmpty
  exact { h with
    text := ⟨same.mapped (apart (by decide +kernel)) h.text.1, h.text.2⟩
    p2sh := ⟨⟨same.mapped (apart (by decide +kernel)) h.p2sh.1.1, h.p2sh.1.2⟩, h.p2sh.2⟩
    program := ⟨⟨same.mapped (apart (by decide +kernel)) h.program.1.1, h.program.1.2⟩,
      h.program.2⟩
    release := ⟨same.mapped (apart (by decide +kernel)) h.release.1, h.release.2⟩
    vector := fun _ => vector
    flag := rfl
    bit := rfl
    valid := fun _ => rfl
    off := rfl }

/-- With WITNESS and P2SH enabled, every legal sequence has its
original locking bytes, selected witness projection and runtime. -/
theorem entry (seq : Spend.PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (limit : tokens.length ≤ 1001) (witness : List (List UInt8)) :
    SequenceEntry permissions live live respond (memory bytes witness.isEmpty)
      registers .unknown 0 sp low 0x6000 0x5000 move data (data + word bytes.length)
      bytes tokens flags witness := by
  obtain ⟨_, _, _, stack, _, _, _, _, _, span, gap, read, code, _, image, _⟩ :=
    SequencePool.entry seq small limit witness
  obtain ⟨init, link, sig⟩ := original (empty := witness.isEmpty) small
  exact ⟨0xc0ffee, context small, init, stack, link, rfl, rfl, sig, locking small, span, gap,
    read, code, resources small, image, suffix small witness,
    (runtime (r := registers) (supply small) rfl seq limit).1⟩

/-- The same two-flag fixture and service supply the checked entry
used for the first excess push, including the protected error slot. -/
theorem entryLimit (seq : Spend.PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (limit : tokens.length ≤ 1001) (witness : List (List UInt8)) :
    ExcessEntry permissions live live respond (memory bytes witness.isEmpty)
      registers .unknown 0 sp low 0x6000 0x5000 move data (data + word bytes.length)
      bytes tokens flags witness := by
  obtain ⟨_, _, _, stack, _, _, _, _, _, span, gap, read, code, _, image, _, away, _⟩ :=
    SequencePool.entryLimit seq small limit witness
  obtain ⟨init, link, sig⟩ := original (empty := witness.isEmpty) small
  exact ⟨0xc0ffee, context small, init, stack, link, rfl, rfl, sig, locking small, span, gap,
    read, code, resources small, image, suffix small witness, away,
    (runtime (r := registers) (supply small) rfl seq limit).2⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.Witness
