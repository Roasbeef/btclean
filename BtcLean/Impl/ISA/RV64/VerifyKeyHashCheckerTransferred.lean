import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerBuffer

/-!
  # From the original signature vector to the RV64 local copy

  The checker reloads both vector bounds after allocation. This path
  combines that reload with the concrete byte or bulk transfer before
  the checker commits the new end pointer.

  Checked claims:
  * The copied bytes include every signature byte and the hash mode.
  * The local header has the original capacity and an empty logical range.
  * The key, original caller and saved words remain available.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (headers)
open VerifySequenceFixture (readable regs releases)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open Tokenizer (Keeps)

variable {out : State}

open VerifyWitness (allocate)
open Core.SequencePool (signatureBuffer)

/-- The local vector starts at the allocation, has the supplied
logical end and reserves space for exactly the original count. -/
def SignatureFields (m : Memory) (n : Nat) (stop : Word) : Prop :=
  readLE m (deleteFrame + 8) 8 = signatureBuffer ∧
  readLE m (deleteFrame + 16) 8 = stop ∧
  readLE m (deleteFrame + 24) 8 = signatureBuffer + word n

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The transfer has filled the entire allocation before the end
pointer changes. The path starts at the real allocation response. -/
structure CheckerTransferred (hash signature key : List UInt8) (ptr address array : Word)
    (r q : Nat → Word) (s t : State) : Prop where
  /-- The header writes precede the selected copy path. -/
  path : ∃ u, CheckedTrace permissions s u ∧
    SignatureTransfer (retained ptr address array signature key) ptr signature.length u t ∧
    u.mem = prepareSignature s.mem signature.length ∧
    Core.Copy.Prefix u.mem t.mem ptr signatureBuffer signature.length signature.length
  /-- Execution rejoins at the end pointer store. -/
  pc : t.pc = coreRV64CheckECDSASignatureBase + 260
  /-- Both the capacity end and the original checker inputs remain live. -/
  held : SignatureLive q t.regs signature.length
  /-- The pending vector still records zero logical length. -/
  fields : SignatureFields t.mem signature.length signatureBuffer
  /-- The signature and hash mode are present in the new buffer. -/
  copied : Core.ScriptRange t.mem signatureBuffer
    (signatureBuffer + word signature.length) signature
  /-- The caller, local key and saved words remain intact. -/
  memory : CheckerMemory hash signature key ptr address array r q t.mem

/-- The two loads and all subsequent writes use the actual allocated
vector and end with a copy of the full original signature. -/
theorem CheckerAllocated.transferWith {bits : Word}
    (h : CheckerAllocated hash signature key ptr address array r s t)
    (args : CheckerArgsWith array s.regs bits) (size : hash.length = 20)
    (pos : 0 < signature.length) (bound : signature.length ≤ 520) (keyBound : key.length ≤ 65) :
    ∃ out, CheckerTransferred hash signature key ptr address array r s.regs t out := by
  obtain ⟨_, _, _, _, new⟩ := h.path
  have code := h.memory.inputs.image.mapped size (imageIndex coreRV64CheckECDSASignatureBase)
    (code := coreRV64CheckECDSASignature) rfl (by decide +kernel)
  have ex := executable .checkECDSA (by decide +kernel)
  have vector := signatureHeader h.memory.inputs.store
  have ptrSig : t.regs 9 = array := h.held.2.2.1.trans args.2.2.1
  rw [← ptrSig] at vector
  obtain ⟨u, run, pc, dest, src, len, one, held, same⟩ :=
    checkerPrepare code ex h.held vector h.args.1 h.args.2 pos bound
  rw [← h.pc] at run
  have writes : Framed t.mem u.mem deleteFrame 64 := by
    rw [same]
    exact fun _ _ gap => prepareSignature_frame t.mem _ _ _ (gap.storeField 0 32 (by decide))
  have pending := h.memory.low writes size keyBound
  have input := payloadInput pending.inputs.store bound
  obtain ⟨v, path, stop, liveAt, copy⟩ := copySignature pending.inputs.image size pc
    dest src len one held pos bound input.read pending.inputs.signatureSpan new.fresh
  refine ⟨v, ⟨u, run, path, same, copy⟩, stop, liveAt, ?_, ?_,
    pending.signatureBufferWrite size bound keyBound new.fresh copy.1⟩
  · have frame := copy.1
    unfold Framed at frame
    have small : signature.length ≤ 784 := by omega
    simp (disch := exact bufferGap small (by decide)) only [SignatureFields, frame]
    rw [same]
    simp (disch := decide) only [prepareSignature, store64, DisjointRead.read_field,
      Scan.read_eight, true_and]
  refine ⟨?_, input.source.bound, ?_⟩
  · have fit := new.fresh.2.2.2.1
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : signature.length < 2 ^ 64), Nat.mod_eq_of_lt fit]
  intro i hi
  rw [copy.2 i hi, input.source.contents i hi]

/-- The two loads and all subsequent writes use the actual allocated
vector and end with a copy of the full original signature. -/
theorem CheckerAllocated.transfer
    (h : CheckerAllocated hash signature key ptr address array r s t)
    (args : CheckerArgs array s.regs) (size : hash.length = 20)
    (pos : 0 < signature.length) (bound : signature.length ≤ 520) (keyBound : key.length ≤ 65) :
    ∃ out, CheckerTransferred hash signature key ptr address array r s.regs t out := by
  exact CheckerAllocated.transferWith (bits := 0) h args size pos bound keyBound

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
