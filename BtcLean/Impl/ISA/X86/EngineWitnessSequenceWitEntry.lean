import BtcLean.Impl.ISA.X86.EngineWitnessSequenceWitCalls

/-!
  # The WITNESS-enabled btcd entry for both depth cases

  A positive count uses the checked conversion path in NewEngine.
  A zero count returns an engine with both stacks initialized. The
  ordinary and first-excess cases then share their starting state.

  Checked claims:
  * Both constructor routes have all required inputs.
  * The execution images and responder support every reached call,
    including the first excess depth.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.SequenceWit

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live high separate prior priorSpan window)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count n : Nat} {bytes : List UInt8} {tokens : List Script.Token}

open BtcLean.Impl.ISA.X86.Execute

/-- The checked constructor can reach Execute with an empty selected witness. -/
theorem machineAbsent {flags : Script.Flags}
    (valid : i < count) (fit : count ≤ 2 ^ 21) (seq : PushSequence bytes tokens)
    (small : bytes.length ≤ 10000) (depth : tokens.length ≤ 1003)
    (on : flags.witness = true) (hash : flags.p2sh = true) :
    PushSequenceAbsentEntry permissions live respond (memory i count 0 bytes) (regs i bytes)
      .unknown old 0 0x5000 (entry valid fit small 0) bytes tokens.length flags := by
  have ok := ordered (n := 0) valid fit small
  obtain ⟨env, fields, clean, push, minimal, bit, bip16, stack, lo, hi, link, runtime, free,
    safe, code, sig, pk, len, support, allocations, helper, _⟩ :=
    machineUnexpected valid fit seq small on hash (by decide : 0 < 2 ^ 63)
  refine ⟨fields, bit, bip16, helper.build, helper.test, env, clean, push, minimal, stack, lo,
    hi, link, runtime, free, safe, code, sig, pk, len, support, allocations, transaction,
    ?_, ?_, ?_, ?_, by decide, calls depth⟩
  · exact ⟨reload ok 16 rfl (text 24 rfl (by decide +kernel)),
      reload ok 17 rfl (text 25 rfl (by decide +kernel)),
      reload ok 15 rfl (text 23 rfl (by decide +kernel))⟩
  · exact ⟨reload ok 13 rfl (text 21 rfl (by decide +kernel)),
      reload ok 20 rfl (text 27 rfl (by decide +kernel)),
      reload ok 35 rfl (descriptor 41 rfl (by decide +kernel)), readable (by decide)⟩
  · exact ⟨reload ok 26 rfl (text 32 rfl (by decide +kernel)),
      helper.box, helper.table⟩
  · exact ⟨reload ok 14 rfl (text 22 rfl (by decide +kernel)),
      reload ok 24 rfl (text 30 rfl (by decide +kernel)),
      reload ok 25 rfl (text 31 rfl (by decide +kernel))⟩

/-- The same initialized stack and conversion service support the depth check. -/
theorem limitMachineAbsent {flags : Script.Flags}
    (valid : i < count) (fit : count ≤ 2 ^ 21) (seq : PushSequence bytes tokens)
    (small : bytes.length ≤ 10000) (depth : tokens.length = 1001)
    (on : flags.witness = true) (hash : flags.p2sh = true) :
    PushLimitAbsentEntry permissions live respond (memory i count 0 bytes) (regs i bytes)
      .unknown old 0 0x5000 (entry valid fit small 0) bytes 0 flags := by
  obtain ⟨fields, bit, bip16, build, test, env, clean, push, minimal, stack, lo, hi, link,
    runtime, free, safe, parser, sig, pk, len, support, allocations, src, images, code, drop, _,
    ret, ready⟩ := machineAbsent valid fit seq small (by omega) on hash
  refine ⟨fields, bit, bip16, build, test, env, clean, push, minimal, stack, lo, hi, link,
    runtime, free, safe, parser, sig, pk, len, support, allocations, src, images, code,
    ⟨drop.convert, drop.table⟩, ret, ?_⟩
  intro vm pair main alt s result
  obtain ⟨clear, during, saved, reply, _⟩ := ready vm pair main alt s result
  exact ⟨clear, during, ⟨fun _ _ h _ => h.mono saved.original, saved.stack, saved.engine⟩,
    reply⟩

/-- The actual witness count selects the ordinary entry or the
constructor rejection, with WITNESS and BIP16 set on both paths. -/
theorem machine {flags : Script.Flags}
    (valid : i < count) (fit : count ≤ 2 ^ 21) (seq : PushSequence bytes tokens)
    (small : bytes.length ≤ 10000) (depth : tokens.length ≤ 1003)
    (on : flags.witness = true) (hash : flags.p2sh = true)
    (w : List (List UInt8)) (fits : w.length < 2 ^ 63) :
    if w.isEmpty then
      PushSequenceAbsentEntry permissions live respond (memory i count w.length bytes)
        (regs i bytes) .unknown old 0 0x5000 (entry valid fit small w.length)
        bytes tokens.length flags
    else
      UnexpectedEntry permissions live respond (memory i count w.length bytes)
        (regs i bytes) .unknown old 0 (entry valid fit small w.length) bytes w.length flags := by
  split
  · rename_i empty
    rw [List.isEmpty_iff.mp empty]
    exact machineAbsent valid fit seq small depth on hash
  exact machineUnexpected valid fit seq small on hash fits

/-- The same count selects the constructor route on a script
containing exactly one push above the stack depth limit. -/
theorem limitMachine {flags : Script.Flags}
    (valid : i < count) (fit : count ≤ 2 ^ 21) (seq : PushSequence bytes tokens)
    (small : bytes.length ≤ 10000) (depth : tokens.length = 1001)
    (on : flags.witness = true) (hash : flags.p2sh = true)
    (w : List (List UInt8)) (fits : w.length < 2 ^ 63) :
    if w.isEmpty then
      PushLimitAbsentEntry permissions live respond (memory i count w.length bytes)
        (regs i bytes) .unknown old 0 0x5000 (entry valid fit small w.length) bytes w.length flags
    else
      UnexpectedEntry permissions live respond (memory i count w.length bytes)
        (regs i bytes) .unknown old 0 (entry valid fit small w.length) bytes w.length flags := by
  split
  · rename_i empty
    rw [List.isEmpty_iff.mp empty]
    exact limitMachineAbsent valid fit seq small depth on hash
  exact machineUnexpected valid fit seq small on hash fits

end BtcLean.Impl.ISA.X86.EngineWitness.SequenceWit
