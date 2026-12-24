import BtcLean.Impl.ISA.X86.EngineWitnessParserReturnFrame
import BtcLean.Impl.ISA.X86.EngineWitnessEncodingReturnFrame
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyEncoding
import BtcLean.Impl.ISA.Spend.SignatureSpace

/-!
  # The x86-64 return frames after an empty key

  The original signature still has a method byte. Its prefix fits
  its own backing array regardless of the second item's empty payload.

  Checked claims:
  * The empty-key calls supply the shared parser and encoding frames.
  * The first push contains enough space for the signature prefix.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script
open Spend Tokenizer
open X86.NewEngine X86.Execute

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {op method : UInt8} {sig : List UInt8}
  {m : Memory} {s t u : State} {flags : Script.Flags}

/-- The empty-key call supplies the parser's links, signature and frame. -/
theorem EmptyKeyParserCall.returnFrame
    (call : EmptyKeyParserCall m flags i sig signature op s t) :
    ParserReturnFrame m flags i signature s t :=
  ⟨call.path, call.engine, call.links, call.sigBytes, call.guard, call.fields,
    call.kept, call.code⟩

/-- The empty-key encoding call supplies the same saved parser state,
return link and protected regions. -/
theorem EmptyKeyEncodingRequest.returnFrame
    (entry : EmptyKeyEncodingRequest m flags i sig signature op s t u method) :
    EncodingReturnFrame m t u method :=
  ⟨entry.call, entry.link, entry.state, entry.guard, entry.kept, entry.code⟩

/-- The prefix before the method byte fits in the original signature
capacity when the following push contains an empty public key. -/
theorem EmptyKeyParserCall.signaturePrefix
    (call : EmptyKeyParserCall m flags i sig signature op s t)
    (unlock : ZeroKeyPush sig signature op) :
    (word signature.data.dropLast.length).toNat ≤
      (sliceCapacity 0 sig.length signature.opcode).toNat := by
  have pos := call.sigBytes.2.2.2.1
  have wider : OpcodeTable.width signature.opcode ≠ 1 := by
    intro one
    obtain ⟨tail, _, _, _, _, read, _⟩ := unlock
    rw [(Token.read_consumes read).1] at one
    rw [OpcodeTable.read_of_width_one signature.opcode tail one] at read
    obtain ⟨eq, _⟩ := Prod.mk.inj (Option.some.inj read)
    rw [← eq] at pos
    exact Nat.lt_irrefl 0 pos
  have short := unlock.length
  have bound := unlock.parses
  rw [Parses, unlock.readAll] at bound
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Token.byteSize] at bound
  rw [List.length_dropLast, sliceCapacity, ite_eq_right wider, word, word,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
