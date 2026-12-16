import BtcLean.Impl.ISA.X86.EngineWitnessDispatchSite

/-!
  # Reading the immutable checker arguments

  Checked claims:
  * The three pairs of pointer and length words in the
    entered record follow the saved receiver and the digest.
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

open BtcLean.Impl.ISA.RV64.EngineWitness (low)
variable {o j l z result out dest : State} {link : Word} {bytes : List UInt8}


/-- The entered checker reads its key, DER prefix and digest from
the first, second and fourth slices of the local record. -/
theorem DispatchCall.words (call : DispatchCall y d) :
    readLE d.mem (packetPtr + 8) 8 = readLE y.mem (resultSP + 432 + 56) 8 ∧
    readLE d.mem (packetPtr + 16) 8 = readLE y.mem (resultSP + 432 + 64) 8 ∧
    readLE d.mem (packetPtr + 32) 8 = readLE y.mem (resultSP + 432 + 32) 8 ∧
    readLE d.mem (packetPtr + 40) 8 = readLE y.mem (resultSP + 432 + 40) 8 ∧
    readLE d.mem (packetPtr + 80) 8 = y.regs 0 ∧ readLE d.mem (packetPtr + 88) 8 = y.regs 3 := by
  rw [call.mem]
  rw [show packetPtr + 8 = removalSP + 8 + word 56 by decide]
  rw [show packetPtr + 16 = removalSP + 8 + word (56 + 8) by decide]
  rw [show packetPtr + 32 = removalSP + 8 + word 80 by decide]
  rw [show packetPtr + 40 = removalSP + 8 + word (80 + 8) by decide]
  rw [show packetPtr + 80 = removalSP + 8 + word 128 by decide]
  rw [show packetPtr + 88 = removalSP + 8 + word (128 + 8) by decide]
  unfold dispatchMem dispatchFields dispatchSlice
  have old : ∀ a : Word, DisjointRead (removalSP + 8) 152 a 8 →
      readLE (checkBlankMem y.mem (removalSP + 8)) a 8 = readLE y.mem a 8 :=
    fun a => checkBlankMem_frame a 8
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [DisjointRead.read_store, readLE_store64, old, and_self]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
