import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireWordArea

/-!
  # The x86-64 checked SHA request for an encoded input word

  Checked claims:
  * The emitted four bytes, receiver and actual link satisfy the SHA service contract.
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

variable {seq : Bool} {field : UInt32}

/-- Either helper supplies its measured scratch slice and consumes
exactly its first four bytes, leaving its capacity at eight. -/
theorem WireWordSend.request {row : Word} (port : WireWordPort body seq field prior row s)
    (send : WireWordSend port.space.outputs.grant seq field s u)
    (room : prior.length + 4 < 2 ^ 64) :
    ShaWriteRequest (hashAccess port.space.outputs.grant) (wireWordLink seq) prior
      (Codec.encode field) u := by
  obtain ⟨obj, src, len, cap⟩ := send.args
  refine (send.writer port.ready).request port.space send.pc.1 ?_ send.caller.1 send.caller.2.1
    (by cases seq <;> decide) (by cases seq <;> decide) obj ?_ ?_ ?_ ?_ ?_ send.bytes ?_
  · rw [send.caller.1, send.mem, wordPushed, readLE_store64]
  · rw [src, len]; exact cloneRead (CloneOutput.prior port.space) (by decide)
  · rw [len, cap]; decide
  · rw [src]; exact .inr (by decide)
  · rw [src, len]; decide
  · rw [src, len]; exact separate (by decide) (by decide) (by decide)
  have width : (Codec.encode field).length = 4 := encodeBitVecLE_length _ _
  rwa [width]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
