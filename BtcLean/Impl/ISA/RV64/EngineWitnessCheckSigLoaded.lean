import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigDispatch

/-!
  # The RV64 CHECKSIG entry with the pinned handler in memory

  Checked claims:
  * The CHECKSIG handler, its stack helper and the goroutine
    guard are available at the reached call.
  * Extending the execution uses that same call after the
    same script selection and earlier responses.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}

variable {y : State}

variable {stringScratch boxScratch : Memory}

variable {result final : State}


/-- The received entry has both executable images and the guard
word read by the Go prologues. -/
structure CheckSigCode (m : Memory) : Prop where
  /-- The linked opcodeCheckSig body is executable. -/
  handler : Loaded live old m btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig
    (TextAccess permissions btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
  /-- The two stack pops use the same indexed removal helper. -/
  nip : Loaded live old m btcdRV64NipNBase btcdRV64NipN
    (TextAccess permissions btcdRV64NipNBase btcdRV64NipN.size)
  /-- The guard retains its initial value. -/
  guard : readLE m (0x6000 + 16) 8 = 0x7000

/-- The actual dispatcher call preserves the handler, stack
helper and thread guard installed for the constructor. -/
theorem CheckSigCallFrom.loadedIn {init : Nat → Word} {initial : Memory}
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (call : CheckSigCallFrom initial
      init sig h signature key z a) :
    CheckSigCode a.mem := by
  have kept := call.2.1.2.2.kept
  exact ⟨(DigestLayout.codeIn ok 36 rfl (by decide +kernel)).after kept,
    (equalCodeIn ok).nip.after kept,
    (kept _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans
      (DigestLayout.guardIn ok)⟩

/-- The clear-flags call reaches the loaded CHECKSIG and stack helper. -/
theorem CheckSigCall.loadedIn {initial : Memory}
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (call : CheckSigCall initial
      i sig h signature key z a) :
    CheckSigCode a.mem :=
  CheckSigCallFrom.loadedIn ok call

/-- The original caller specializes this path to its initial memory. -/
theorem CheckSigCall.loaded
    (ok : Segment.ordered 0
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)) = true)
    (call : CheckSigCall (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
      i sig h signature key z a) :
    CheckSigCode a.mem :=
  CheckSigCall.loadedIn (.stock ok) call

/-- The selected execution, matching CHECKSIG call and its
continuation share one set of reached states. -/
def CheckSigThroughIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token)
    (post : State → Prop) : Prop :=
  EqualThroughIn m i sig h signature key fun v =>
    ∃ s out u, ∀ stringScratch boxScratch : Memory, ∃ y result z a,
      VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch ∧
      EqualReturns y result ∧ CheckReady m i sig h signature key result z ∧
      CheckSigCall m i sig h signature key z a ∧ CheckSigCode a.mem ∧ post a

/-- The same checkpoint in the original zero-filled caller. -/
def CheckSigThrough (i count : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (post : State → Prop) : Prop :=
  CheckSigThroughIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key post

/-- A continuation proved from the reached arguments and images
extends the same checked run for every prior response. -/
theorem CheckSigThroughIn.continueWith {initial : Memory} {P Q : State → Prop}
    (reach : CheckSigThroughIn initial i sig h signature key P)
    (step : ∀ z a, CheckSigCall initial i sig h signature key z a →
      CheckSigCode a.mem → P a → Q a) :
    CheckSigThroughIn initial i sig h signature key Q := by
  apply EqualThroughIn.continueWith reach
  rintro _ _ _ _ _ ⟨s, out, u, post⟩
  refine ⟨s, out, u, fun left right => ?_⟩
  obtain ⟨y, result, z, a, done, ret, check, call, code, prior⟩ := post left right
  exact ⟨y, result, z, a, done, ret, check, call, code, step z a call code prior⟩

/-- The original caller specializes this continuation to its initial memory. -/
theorem CheckSigThrough.continueWith {P Q : State → Prop}
    (reach : CheckSigThrough i count sig h signature key P)
    (step : ∀ z a, CheckSigCall (DigestLayout.memory i count sig
      (Script.payToPubKeyHashScript h)) i sig h signature key z a →
      CheckSigCode a.mem → P a → Q a) :
    CheckSigThrough i count sig h signature key Q :=
  CheckSigThroughIn.continueWith reach step

/-- When the key digest matches, the selected input reaches
the mapped CHECKSIG entry with both unlocking items intact. -/
theorem checkSigLoadedIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    CheckSigThroughIn initial i sig h signature key (fun _ => True) := by
  apply EqualThroughIn.continueWith (checkSigDispatchIn valid fit unlock size same ok)
  rintro _ _ _ _ _ ⟨s, out, u, post⟩
  refine ⟨s, out, u, fun left right => ?_⟩
  obtain ⟨y, result, z, a, done, ret, check, call⟩ := post left right
  exact ⟨y, result, z, a, done, ret, check, call, call.loadedIn ok, trivial⟩

/-- The original caller specializes this path to its initial memory. -/
theorem checkSigLoaded (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    CheckSigThrough i count sig h signature key (fun _ => True) :=
  checkSigLoadedIn valid fit unlock size same (stock valid fit unlock size)


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
