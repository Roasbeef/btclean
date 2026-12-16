import BtcLean.Impl.ISA.X86.EngineWitnessSigningCompactRequest

/-!
  # The writer after a bounded SHA response

  Checked claims:
  * The two stack areas and digest update fit inside the original signing frame.
  * The live code and writer survive each incremental response.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The witnessed SHA response can change only its stack areas and the receiver. -/
theorem ShaWriteGrant.effect (reply : ShaWriteGrant scratch link prior payload t u)
    (top : t.regs 4 = sp) (target : t.regs 0 = hashPtr) :
    StreamFrame t.mem u.mem sp hashPtr := by
  rw [← top, ← target]
  exact reply.frame

/-- The SHA response remains inside the encoder stack and digest object. -/
theorem wireEffect (frame : StreamFrame m heap sp hashPtr)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + 40 ≤ serializerSP.toNat) :
    HashFrame m heap 392 := by
  have upper : serializerSP.toNat ≤ 0x9000 := by decide
  have low : (0x7000 : Word).toNat = 0x7000 := by decide
  have off : (sp + 8).toNat = sp.toNat + 8 :=
    BitVec.toNat_add_of_lt (by change sp.toNat + 8 < 2 ^ 64; omega)
  intro a n stack area
  apply frame
  · exact wireStackField stack low.ge
      (by have : 0x7000 ≤ serializerSP.toNat := by decide
          unfold shaScratch; omega)
  · exact wireStackField stack (by omega) (by omega)
  exact area.storeField 0 120 (by decide)

/-- Every bounded response retains the dynamic writer and the new prefix. -/
theorem WireWriter.append (ready : WireWriter t.mem prior)
    (reply : ShaWriteGrant scratch link prior payload t u)
    (top : t.regs 4 = sp) (target : t.regs 0 = hashPtr)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + 40 ≤ serializerSP.toNat) :
    WireWriter u.mem (prior ++ payload) := by
  have frame := reply.effect top target
  have upper : serializerSP.toNat ≤ 0x9000 := by decide
  have table : 0x9000 ≤ (writerPtr + 24).toNat := by decide
  have off : (sp + 8).toNat = sp.toNat + 8 :=
    BitVec.toNat_add_of_lt (by change sp.toNat + 8 < 2 ^ 64; omega)
  have limit : (0x7000 : Word).toNat + shaScratch sp ≤ 0x9000 := by
    change 0x7000 + (sp.toNat - 0x7000) ≤ _
    omega
  apply ready.after (wireEffect frame lo hi)
  · exact frame _ _ (separate (by omega) (by decide) (.inl (limit.trans table)))
      (separate (by omega) (by decide) (.inl (by omega)))
      (separate (by decide) (by decide) (by decide))
  rw [← target]
  exact reply.stream

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
