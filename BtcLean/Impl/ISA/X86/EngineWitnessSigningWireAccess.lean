import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireHash

/-!
  # The x86-64 SHA method under the array grants

  Checked claims:
  * The loaded SHA writer remains executable after the four grants.
  * A high or empty source avoids the private stack and every possible spill.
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

/-- Lifting a prior checked access to the SHA routines across the
four allocations preserves the exact executable range and data bounds. -/
theorem WireWriter.shaMethod (ready : WireWriter m prior)
    (space : TxCopy.Buffers permissions body) :
    Loaded live old m btcdAMD64ShaWriteBase btcdAMD64ShaWrite
      (UserSpan (hashAccess space.outputs.grant).executable btcdAMD64ShaWriteBase
        btcdAMD64ShaWrite.size) := by
  obtain ⟨mapped, ex, span⟩ := ready.methods.shaWrite
  refine ⟨mapped, ex.mono ?_, span⟩
  intro a seen
  exact ⟨seen.1, ((hashAfterCopies space).exactAccess.1 a).mpr
    ((hashOriginal.exactAccess.1 a).mp seen.2)⟩

/-- A transmitted slice outside the bounded SHA stack avoids both
the private scratch and the four possible caller spills. A zero-length
slice requires no source address. -/
theorem wireSeparate {src : Word}
    (lo : 0x7000 + 80 ≤ sp.toNat) (hi : sp.toNat + 40 ≤ 0x9000)
    (address : n = 0 ∨ 0x9000 ≤ src.toNat) (limit : src.toNat + n ≤ 2 ^ 47) :
    DisjointRead 0x7000 (shaScratch sp) src n ∧ DisjointRead (sp + 8) 32 src n := by
  rcases address with zero | high
  · exact ⟨fun _ h => by omega, fun _ h => by omega⟩
  have off : (sp + 8).toNat = sp.toNat + 8 :=
    BitVec.toNat_add_of_lt (by change sp.toNat + 8 < 2 ^ 64; omega)
  have lower : (0x7000 : Word).toNat + shaScratch sp = sp.toNat := by
    change 0x7000 + (sp.toNat - 0x7000) = _
    omega
  exact ⟨separate (by omega) (by omega) (.inl (by omega)),
    separate (by omega) (by omega) (.inl (by omega))⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
