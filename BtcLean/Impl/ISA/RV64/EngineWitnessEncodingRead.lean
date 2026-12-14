import BtcLean.Impl.ISA.RV64.ExecuteEncodingFrame
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierParser

/-!
  # The RV64 last-byte read on the actual signature

  Checked claims:
  * Any nonempty selected signature has a readable final byte at the
    parser's computed offset. A one-byte signature has an empty prefix.
  * The checked call supplies the same signature pointer and capacity.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {m heap : Memory} {z a s t u v w out : State} {x : Word} {n : Nat}

variable {body : TxBody} {input : TxIn}

open BtcLean.Impl.ISA.Scan (Framed)

/-- The byte parser reserves eighty bytes before inspecting the signature. -/
def encodingSP : Word := parserSP - 80

/-- An argument's last valid byte is at the computed shortened length,
which is also the exact length of the signature without its hash type. -/
theorem ParserSlice.lastOffset {ptr len : Word} {bytes : List UInt8}
    (arg : ParserSlice m heap ptr len bytes) :
    len + -1 = word bytes.dropLast.length ∧ (len + -1).toNat < len.toNat := by
  obtain ⟨rfl, _, _, positive, limit⟩ := arg
  have count : (word bytes.length).toNat = bytes.length := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have room : (1 : Word).toNat ≤ (word bytes.length).toNat := by
    rw [count]
    exact positive
  rw [← BitVec.sub_eq_add_neg]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le room, count, List.length_dropLast, word,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [BitVec.toNat_sub_of_le room, count]
  change bytes.length - 1 < bytes.length
  omega

/-- The actual signature's final byte determines the hash type.
Its load is readable and outside the complete parser spill range. -/
theorem ParserSlice.method {ptr len : Word} {bytes : List UInt8}
    (arg : ParserSlice m heap ptr len bytes) :
    ∃ method : UInt8, bytes.getLast? = some method ∧
      DataAccess permissions.readable (ptr + (len + -1)) 1 ∧
      readLE heap (ptr + (len + -1)) 1 = method.toBitVec.zeroExtend 64 ∧
      DisjointRead encodingSP 144 (ptr + (len + -1)) 1 := by
  rw [arg.lastOffset.1, List.length_dropLast]
  obtain ⟨_, view, contents, pos, _⟩ := arg
  have last : bytes.length - 1 < bytes.length := by omega
  have gap : DisjointRead encodingSP 144 ptr bytes.length :=
    outside (by decide) (by decide) view.backing view.outside
  refine ⟨bytes[bytes.length - 1], ?_, ⟨Nat.mod_one _, view.access.field _ 1 last⟩, ?_,
    gap.field _ 1 last⟩
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem last]
  rw [readByte, contents _ last]

/-- The parser reaches checkSignatureEncoding with the selected
signature's original final byte stored separately. -/
theorem ParserEntry.encoding (entry : ParserEntry m body i sig h signature key a s t) :
    ∃ (method : UInt8) (u : State), signature.data.getLast? = some method ∧
      EncodingCall permissions encodingSP method t u := by
  obtain ⟨method, last, access, data, gap⟩ := entry.sigBytes.method
  have code := entry.code (base := btcdRV64ParseBaseSigAndPubkeyBase)
    (bytes := btcdRV64ParseBaseSigAndPubkey) 5 rfl
  obtain ⟨top, thread⟩ := entry.path.regs
  obtain ⟨u, call⟩ :=
    callEncoding (sp := encodingSP) code.1 code.2.1 (separate (by decide) (by decide) (by decide))
      (writable (by decide) (by decide)) (by decide) top
      (by rw [thread]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [thread, entry.guard]; decide)
      entry.path.pc entry.sigBytes.lastOffset.2 access data gap
      (by rw [entry.engine]; exact ⟨by decide, readable (by decide)⟩)
      (by simpa using entry.flags)
      (by rw [entry.engine]; exact separate (by decide) (by decide) (by decide))
  exact ⟨method, u, last, call⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
