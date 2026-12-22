import BtcLean.Impl.ISA.X86.EngineWitnessDispatchUpper

/-!
  # The linked signature-check methods

  Checked claims:
  * The original selected fixture supplies both new methods
    with executable spans in the protected text interval.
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

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment high)

variable {h : List UInt8}

/-- The selected caller installs both verification methods. -/
theorem checkPlacedIn {count : Nat} {pk : List UInt8}
    (all : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments)) :
    Segment.Installed m checkImages := by
  apply all.subset (by decide +kernel)
  intro seg mem
  have seen : seg ∈ verifierSegments := by
    rw [verifierSegments, List.mem_insertionSort, List.mem_append]
    exact Or.inl (List.mem_append_left _ (List.mem_append_right _ mem))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

/-- The original clear-flag layout installs the same verification methods. -/
theorem checkPlaced (valid : i < body.inputs.val.length)
    (fit : body.inputs.val.length ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) (input : TxIn) :
    Segment.Installed (verifierMemory body i input sig h) checkImages := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have all : Segment.Installed (verifierMemory body i input sig h)
      (SplitFixture.parts i body.inputs.val.length sig (Script.payToPubKeyHashScript h)
        verifierSegments) :=
    .overlay (SplitFixture.ordered valid fit small bound verifierFits)
  exact checkPlacedIn all

/-- Each additional linked method is mapped, executable and protected from caller writes. -/
theorem checkCode {a : Word} {bytes : Array (BitVec 8)}
    (ok : Segment.Installed m checkImages)
    (j : Nat) (idx : checkImages[j]? = some (.image a bytes)) :
    Loaded live old m a bytes (UserSpan permissions.executable a bytes.size) := by
  have all : checkImages.all (fun s => decide (0x400000 ≤ s.start.toNat ∧
      s.start.toNat + s.size ≤ 0x800000)) = true := by
    decide +kernel
  have fit : 0x400000 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x800000 :=
    of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_iff_getElem?.mpr ⟨j, idx⟩))
  have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) fit.1
  refine ⟨ok.mapped idx, interval (by omega) ?_, high (by omega) (by omega),
    separate (by decide) (by omega) (.inl after)⟩
  intro x start last
  exact ⟨by omega, fit.1.trans start, last.trans_le fit.2⟩


/-- All four verifier methods and the original CHECKSIG caller are
executable in the reached memory with the goroutine guard intact. -/
structure DispatchImages (m : Memory) : Prop where
  /-- The original handler, wrapper and guard remain installed. -/
  original : CheckSigCode m
  /-- The embedded base method receives the digest. -/
  base : Loaded live old m btcdAMD64BaseSigVerifierVerifyBase btcdAMD64BaseSigVerifierVerify
    (UserSpan permissions.executable btcdAMD64BaseSigVerifierVerifyBase
      btcdAMD64BaseSigVerifierVerify.size)
  /-- The cache test runs in the linked checker. -/
  cache : Loaded live old m btcdAMD64CheckSignatureBase btcdAMD64CheckSignature
    (UserSpan permissions.executable btcdAMD64CheckSignatureBase btcdAMD64CheckSignature.size)
  /-- This method dispatches on the kind byte. -/
  kind : Loaded live old m btcdAMD64VerifySigCheckBase btcdAMD64VerifySigCheck
    (UserSpan permissions.executable btcdAMD64VerifySigCheckBase btcdAMD64VerifySigCheck.size)
  /-- The primitive has its measured entry and text. -/
  primitive : Loaded live old m btcdAMD64ECDSAVerifyBase btcdAMD64ECDSAVerify
    (UserSpan permissions.executable btcdAMD64ECDSAVerifyBase btcdAMD64ECDSAVerify.size)

/-- A memory preserving the selected image supplies the full method chain. -/
theorem dispatchImagesIn {start : Memory} {pk : List UInt8} {count : Nat}
    (first : Segment.Installed start (DigestLayout.parts i count sig pk))
    (second : Segment.Installed start verifierImages)
    (legacy : Segment.Installed start legacyImages) (check : Segment.Installed start checkImages)
    (kept : Core.Heap.Preserved live old 296 start m) : DispatchImages m := by
  exact ⟨.ofImage first kept, (verifierCode second 5 rfl).after kept,
    (legacyCode legacy 6 rfl).after kept, (checkCode check 1 rfl).after kept,
    (checkCode check 0 rfl).after kept⟩

/-- The clear-flag fixture supplies the linked dispatcher and primitive. -/
theorem dispatchImages (valid : i < body.inputs.val.length)
    (fit : body.inputs.val.length ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (kept : Core.Heap.Preserved live old 296 (verifierMemory body i input sig h) m) :
    DispatchImages m := by
  obtain ⟨first, second⟩ := verifierInstalled (body := body) valid fit unlock size input
  have legacy := legacyInstalled (body := body) valid fit unlock size input
  have check := checkPlaced (body := body) valid fit unlock size input
  exact dispatchImagesIn first second legacy check kept

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
