import BtcLean.Impl.ISA.RV64.ExecuteEncodingCall

/-!
  # RV64 signature parser readbacks at the encoding check

  Checked claims:
  * The two saved links, both data pointers, key header and reduced
    signature header retain their exact values.
  * The saved hash-type word is the original last byte, zero-extended.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {method : UInt8}

/-- Reads disjoint from the parser's frame and seven incoming words
agree with their pre-call values. -/
theorem EncodingCall.frame (call : EncodingCall p sp method s t) :
    Framed s.mem t.mem sp 144 := by
  rw [call.memory]
  exact Framed.write (by decide) encodingWords_framed

/-- The hash-type slot contains precisely the selected byte. -/
theorem EncodingCall.methodWord (call : EncodingCall p sp method s t) :
    (readLE t.mem (sp + 44) 4).truncate 32 = method.toBitVec.zeroExtend 32 := by
  rw [call.memory, readLE_store32]
  simp [BitVec.truncate, BitVec.zeroExtend]

/-- The seven saved slots retain both pointers and capacities, the
key length, the reduced signature length and the engine. -/
theorem EncodingCall.saved (call : EncodingCall p sp method s t) :
    readLE t.mem (sp + 0) 8 = s.regs 1 ∧
    readLE t.mem (sp + 80) 8 = readLE s.mem (sp + 80) 8 ∧
    readLE t.mem (sp + 88) 8 = s.regs 10 ∧
    readLE t.mem (sp + 96) 8 = s.regs 11 ∧
    readLE t.mem (sp + 104) 8 = s.regs 12 ∧
    readLE t.mem (sp + 112) 8 = s.regs 13 ∧
    readLE t.mem (sp + 48) 8 = s.regs 14 + -1 ∧
    readLE t.mem (sp + 128) 8 = s.regs 15 ∧
    readLE t.mem (sp + 136) 8 = s.regs 16 := by
  simp (disch := decide) only [call.memory, encodingWords, encodingSpills, encodingBegin,
    DisjointRead.read_field, Scan.read_eight, put_apply, ite_eq_left, ite_eq_right, and_self]

end BtcLean.Impl.ISA.RV64.Execute
