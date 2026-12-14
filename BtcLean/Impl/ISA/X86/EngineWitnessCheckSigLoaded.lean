import BtcLean.Impl.ISA.X86.EngineWitnessCheckSigDispatch

/-!
  # The linked x86-64 CHECKSIG body and legacy callees

  Checked claims:
  * The reached handler, stack pop, public-key check, verifier
    constructor and method retain their original executable bytes.
  * The thread guard remains available at this same entry.
    No signature routine has run yet.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

/-- The selected signature path starts with its linked routines in
user text and the actual goroutine guard. -/
structure CheckSigCode (m : Memory) : Prop where
  /-- The caller reaches the opcode handler. -/
  handler : Loaded live old m btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig
    (UserSpan permissions.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
  /-- The two pops use the indexed stack helper. -/
  nip : Loaded live old m btcdAMD64NipNBase btcdAMD64NipN
    (UserSpan permissions.executable btcdAMD64NipNBase btcdAMD64NipN.size)
  /-- The public key check is linked at its own address. -/
  encoding : Loaded live old m btcdAMD64CheckPubKeyEncodingBase btcdAMD64CheckPubKeyEncoding
    (UserSpan permissions.executable btcdAMD64CheckPubKeyEncodingBase
      btcdAMD64CheckPubKeyEncoding.size)
  /-- The legacy verifier constructor is loaded. -/
  base : Loaded live old m btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier
    (UserSpan permissions.executable btcdAMD64NewBaseSigVerifierBase
      btcdAMD64NewBaseSigVerifier.size)
  /-- The verifier's method has a separate linked body. -/
  verify : Loaded live old m btcdAMD64SigVerifierVerifyBase btcdAMD64SigVerifierVerify
    (UserSpan permissions.executable btcdAMD64SigVerifierVerifyBase btcdAMD64SigVerifierVerify.size)
  /-- The thread retains the original stack bound. -/
  guard : readLE m (0x6000 + 16) 8 = 0x7000

/-- A memory preserving the installed image retains all five bodies and
the goroutine stack guard. -/
theorem CheckSigCode.ofImage {pk : List UInt8}
    (ok : Segment.Installed m (DigestLayout.parts i count sig pk))
    (kept : Core.Heap.Preserved live old 296 m heap) : CheckSigCode heap := by
  have image := DigestLayout.parserIn ok
  exact ⟨(DigestLayout.codeIn ok 32 rfl (by decide +kernel)).after kept,
    (DigestLayout.codeIn ok 39 rfl (by decide +kernel)).after kept,
    (DigestLayout.codeIn ok 26 rfl (by decide +kernel)).after kept,
    (DigestLayout.codeIn ok 36 rfl (by decide +kernel)).after kept,
    (DigestLayout.codeIn ok 35 rfl (by decide +kernel)).after kept,
    (kept _ _ image.guard image.apart).trans (ok.readField (i := 6) rfl)⟩

/-- The direct CALL retained the text and guard installed for the
selected scripts, through all preceding runtime and digest responses. -/
theorem CheckSigCall.loadedIn
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (call : CheckSigCall m sig h signature key z out) : CheckSigCode out.mem := by
  obtain ⟨⟨_, _, _, _, _, _, entry⟩, _⟩ := call
  exact CheckSigCode.ofImage ok entry.kept

/-- The same five linked functions and guard are loaded on the original image. -/
theorem CheckSigCall.loaded
    (ok : Segment.ordered 0
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)) = true)
    (call : CheckSigCall (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
      sig h signature key z out) : CheckSigCode out.mem :=
  call.loadedIn (.stock ok)

/-- A continuation starts at the actual loaded entry for every choice
of scratch for the previous hash and EQUALVERIFY services. -/
def CheckSigThrough (i count : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (post : State → Prop) : Prop :=
  let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
  EqualThrough i count sig h signature key fun u =>
    ∀ left right : Memory, ∃ y result z a, VerifiedEqual m sig h signature key u y left right ∧
      EqualReturns y result ∧ CheckReady m sig h signature key result z ∧
      CheckSigCall m sig h signature key z a ∧ CheckSigCode a.mem ∧ post a

/-- A local argument at the reached call extends this execution,
without selecting different earlier service results. -/
theorem CheckSigThrough.continueWith {P Q : State → Prop}
    (reach : CheckSigThrough i count sig h signature key P)
    (step : ∀ z a, CheckSigCall (DigestLayout.memory i count sig
      (Script.payToPubKeyHashScript h)) sig h signature key z a →
      CheckSigCode a.mem → P a → Q a) :
    CheckSigThrough i count sig h signature key Q := by
  apply EqualThrough.continueWith reach
  intro _ _ _ _ _ _ _ _ prior left right
  obtain ⟨y, result, z, a, done, ret, check, call, code, before⟩ := prior left right
  exact ⟨y, result, z, a, done, ret, check, call, code, step z a call code before⟩

/-- Once the key matches the commitment, the linked CHECKSIG handler
is ready to run with its real input arguments and caller frame. -/
theorem checkSigLoaded (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    CheckSigThrough i count sig h signature key (fun _ => True) := by
  have ok := DigestLayout.ordered valid fit (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide))
  apply EqualThrough.continueWith (checkSigDispatch valid fit unlock size same)
  intro _ _ _ _ _ _ _ _ prior left right
  obtain ⟨y, result, z, a, done, ret, check, call⟩ := prior left right
  exact ⟨y, result, z, a, done, ret, check, call, call.loaded ok, trivial⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
