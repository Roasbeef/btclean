import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigKept

/-!
  # Both CHECKSIG operands from the selected input on RV64

  Checked claims:
  * Matching commitments reach the checked continuation at +94.
  * The signature is in registers and the key in the handler frame.
  * The stack is empty, with its original array and capacity.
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

open BtcLean.Impl.ISA.Scan (Framed)

/-- The handler's saved key header, engine pointer and return link
are read back at their actual offsets after the second pop. -/
theorem CheckSigPopped.saved (done : CheckSigPopped sig signature key a out) :
    readLE out.mem (checkSigSP + 424) 8 =
      sliceBase 0xc000 signature.byteSize sig.length key.opcode ∧
    readLE out.mem (checkSigSP + 368) 8 = word key.data.length ∧
    readLE out.mem (checkSigSP + 400) 8 = sliceCapacity signature.byteSize sig.length key.opcode ∧
    readLE out.mem (checkSigSP + 1096) 8 = window 0 ∧
    readLE out.mem (checkSigSP + 720) 8 = window 0 + 288 ∧
    readLE out.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760 := by
  rw [done.result.2.2.2.1]
  unfold afterSignature beforeSignature keySaved afterKey nippedAt checkFrame checkSpills
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · iterate 2
      rw [DisjointRead.read_store (by apply separate <;> decide)]
    exact Scan.read_eight ..
  · iterate 3
      rw [DisjointRead.read_store (by apply separate <;> decide)]
    exact Scan.read_eight ..
  · iterate 4
      rw [DisjointRead.read_store (by apply separate <;> decide)]
    exact Scan.read_eight ..
  · iterate 8
      rw [DisjointRead.read_store (by apply separate <;> decide)]
    exact Scan.read_eight ..
  · iterate 7
      rw [DisjointRead.read_store (by apply separate <;> decide)]
    exact Scan.read_eight ..
  · iterate 9
      rw [DisjointRead.read_store (by apply separate <;> decide)]
    exact Scan.read_eight ..

/-- The engine retains its main array and capacity, with depth zero. -/
theorem CheckSigPopped.main (done : CheckSigPopped sig signature key a out)
    (call : CheckSigCall m i sig h signature key z a) :
    SliceAt out.mem (window 0 + 288) (window 2) 0 1003 := by
  have header := call.2.1.2.2.header
  have empty : readLE out.mem (window 0 + 288 + 8) 8 = 0 := by
    rw [done.result.2.2.2.1]
    unfold afterSignature nippedAt
    rw [Scan.read_eight]
    rfl
  refine ⟨(done.read ?_ ?_).trans header.1, empty, (done.read ?_ ?_).trans header.2.2⟩
  all_goals apply separate <;> decide

/-- A matching key reaches the actual CHECKSIG +94 continuation.
The signature is returned in registers and the key is saved in the
handler frame. No property of the signature is assumed. -/
theorem checkSigPoppedIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    CheckSigThroughIn initial i sig h signature key
      (fun a => ∃ out, CheckSigPopped sig signature key a out) := by
  apply CheckSigThroughIn.continueWith (checkSigLoadedIn valid fit unlock size same ok)
  intro z a call code _
  obtain ⟨t, first⟩ := call.removeKey code
  exact first.removeSignature call code

/-- The original caller specializes this path to its initial memory. -/
theorem checkSigPopped (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    CheckSigThrough i count sig h signature key
      (fun a => ∃ out, CheckSigPopped sig signature key a out) :=
  checkSigPoppedIn valid fit unlock size same (stock valid fit unlock size)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
