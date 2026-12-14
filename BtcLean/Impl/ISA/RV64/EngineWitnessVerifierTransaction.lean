import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierLayout

/-!
  # The stripped transaction at the RV64 verifier entry

  Checked claims:
  * The actual call preserves every listed signature method and all three
    transaction regions, including the two script storage areas.
  * The reached arguments contain the selected key and signature and the
    memory at 0x2000 still represents the full stripped transaction body.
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

/-- The three transaction regions are protected, outside the caller's stack. -/
theorem transactionKept (keep : Core.Heap.Preserved live old 296 m heap) :
    TxFixture.Kept m heap := by
  intro x region
  have frame : old.toNat = 0x7f38 := by decide
  unfold TxFixture.Region at region
  have held : Span live x 1 := by
    rcases region with before | after
    · exact low (by omega)
    exact high (by omega) (by omega)
  have gap : DisjointRead old 296 x 1 := separate (by decide) (by omega) (by omega)
  simpa [word] using keep.byte held gap (by decide : 0 < 1)

/-- The call is at the loaded constructor, with the same key, signature,
thread guard, locking script and complete legacy body as the initial memory. -/
structure VerifierContext (body : TxBody) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) (a t : State) : Prop where
  /-- Both stack pops and the direct call belong to this execution. -/
  call : BaseVerifier sig signature key a t
  /-- Each key byte is available through the first pointer argument. -/
  publicKey : ∀ j (hj : j < key.data.length), t.mem (t.regs 10 + word j) = key.data[j].toBitVec
  /-- Each signature byte is available through the second pointer argument. -/
  signature : ∀ j (hj : j < signature.data.length),
    t.mem (t.regs 13 + word j) = signature.data[j].toBitVec
  /-- The actual selected input belongs to this stripped transaction. -/
  transaction : TxFixture.BodyAt t.mem 0x2000 i body
  /-- The locking bytes are the caller's own script. -/
  locking : ∀ j (hj : j < (Script.payToPubKeyHashScript h).length),
    t.mem (0x9000 + word j) = (Script.payToPubKeyHashScript h)[j].toBitVec
  /-- Every signature method is executable at its original address. -/
  code : ∀ {base : Word} {bytes : Array (BitVec 8)} (j : Nat),
    verifierImages[j]? = some (.image base bytes) →
    Loaded live old t.mem base bytes (TextAccess permissions base bytes.size)
  /-- The start of the thread's guard range is unchanged. -/
  guard : readLE t.mem (0x6000 + 16) 8 = 0x7000

/-- The actual constructor's instruction bytes are available on entry. -/
theorem VerifierContext.constructorImage (ctx : VerifierContext body i sig h signature key a t) :
    Loaded live old t.mem btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier
      (TextAccess permissions btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size) :=
  ctx.code 7 rfl

/-- The reached CHECKSIG call identifies the bytes in both slices and
retains the caller's transaction, guard and complete verifier image. -/
theorem BaseVerifier.context (run : BaseVerifier sig signature key a t)
    (call : CheckSigCall (verifierMemory body i input sig h) i sig h signature key z a)
    (code : CheckSigCode a.mem)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (installed : Segment.Installed (verifierMemory body i input sig h)
      (DigestLayout.parts i body.inputs.val.length sig (Script.payToPubKeyHashScript h)))
    (images : Segment.Installed (verifierMemory body i input sig h) verifierImages) :
    VerifierContext body i sig h signature key a t := by
  obtain ⟨pk, sigBytes⟩ := run.contents call
  have keep := run.kept call
  have tx := TxFixture.bodyAt bounds selected script (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide)) verifierFits (transactionKept keep)
  refine ⟨run, pk, sigBytes, tx, ?_, fun j idx => (verifierCode images j idx).after keep, ?_⟩
  · intro j hj
    have len := keyHashLength size
    have held : Span live 0x9000 25 := high (by decide) (by decide)
    have eq := keep.byte held (separate (by decide) (by decide) (by decide)) (hj.trans_eq len)
    exact eq.trans (SplitFixture.lockingIn installed _ hj)
  · exact (run.read (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans code.guard

/-- With this selected input and matching locking hash, the checked caller
reaches the verifier with its two arguments and original transaction. -/
theorem verifierTransaction (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    CheckSigThroughIn (verifierMemory body i input sig h) i sig h signature key fun a =>
      ∃ t, VerifierContext body i sig h signature key a t := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  obtain ⟨installed, images⟩ := verifierInstalled valid fit unlock size input
  apply CheckSigThroughIn.continueWith (baseVerifierIn valid fit unlock size same installed)
  rintro z a call code ⟨t, run, _⟩
  exact ⟨t, run.context call code bounds selected script unlock size installed images⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
