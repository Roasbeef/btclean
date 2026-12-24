import BtcLean.Impl.ISA.RV64.VerifyScriptKeyCopied

/-!
  # The checker's copy of the signature for any script code

  The method allocates a vector of the signature's size and copies every
  byte, including the hash type at the end.

  Checked claims:
  * The allocation is fresh for all caller data.
  * One-byte and longer signatures reach the same update of the vector.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (Flags)
open Core.SequencePool (signatureBuffer)
open VerifySequencePool (permissions respond move)
open VerifySequenceFixture (access executable imageIndex kept)
open VerifyWitness (away sp allocate)
open Tokenizer (word)
open Scan (Framed)
open KeyHash
open KeyHash.Bip66 (argument)
open ScriptDelete (Steps respondDelete resultBuffer reallocEntry resultObject)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap out : Memory} {array buffer ptr address : Word}
  {flags : Flags} {script code signature key : List UInt8} {s t u v w : State} {n : Nat}
  {method : UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]

variable [room : StackRoom (BitVec 64)]

/-- The method holds copies of the key and the whole signature. -/
structure SignatureCopied (script code signature key : List UInt8)
    (buffer ptr address array : Word) (r : Nat → Word) (s t : State) : Prop where
  /-- Library calls lie on this path. -/
  path : Steps s t
  /-- The next instruction publishes the vector's end. -/
  pc : t.pc = coreRV64CheckECDSASignatureBase + 260
  /-- The method's arguments and the vector's end are in registers. -/
  held : SignatureLive s.regs t.regs signature.length
  /-- The vector is allocated and still counts as empty. -/
  fields : SignatureFields t.mem signature.length signatureBuffer
  /-- The allocation holds the signature with its hash type. -/
  copied : Core.ScriptRange t.mem signatureBuffer
    (signatureBuffer + word signature.length) signature
  /-- The inputs and the saved registers are intact. -/
  memory : CheckerInputs 0 script code signature key buffer ptr address array r s.regs t.mem
  /-- The writes stay in the checker's frame and the allocation. -/
  confined : Local s.mem t.mem

omit room in
/-- Both copy paths reach the update of the vector for any locking script. -/
theorem copyBytes {keep : Word → Prop} (image : ScriptImage script s.mem)
    (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64CheckECDSASignatureBase + (if n = 1 then 460 else 252))
    (dest : s.regs 10 = signatureBuffer) (src : s.regs 11 = ptr) (len : s.regs 12 = word n)
    (one : s.regs 15 = 1) (held : SignatureLive r s.regs n)
    (pos : 0 < n) (bound : n ≤ 520) (read : Span permissions.readable ptr n)
    (source : Span keep ptr n)
    (fresh : Core.Heap.Fresh keep permissions.readable permissions.writable 0 0 signatureBuffer n) :
    ∃ t, Steps s t ∧ t.pc = coreRV64CheckECDSASignatureBase + 260 ∧
      SignatureLive r t.regs n ∧ Core.Copy.Prefix s.mem t.mem ptr signatureBuffer n n := by
  have code := image.mapped size (imageIndex coreRV64CheckECDSASignatureBase)
    (code := coreRV64CheckECDSASignature) rfl (by decide +kernel)
  have ex := executable .checkECDSA (by decide +kernel)
  by_cases single : n = 1
  · subst n
    rw [ite_eq_left rfl] at pc
    obtain ⟨t, run, stop, regs, copied⟩ :=
      checkerSingleByte code ex held dest src len one read (fresh.apart source)
    rw [← pc] at run
    exact ⟨t, .checked run, stop, regs, copied⟩
  rw [ite_eq_right single] at pc
  obtain ⟨u, run, site, link, dst, start, count, liveAt, same⟩ :=
    checkerMoveCall code ex held dest src len
  rw [← pc] at run
  obtain ⟨t, ⟨a, stub, _, _, _, _, _, reply, _⟩, stop, regs, copied⟩ :=
    signatureMove ((image.trace run).move size)
      site link liveAt dst start count (by omega) bound read source fresh
  rw [same] at copied
  exact ⟨t, (Steps.checked (run.trans stub)).trans (.reply (respond_kept reply)), stop, regs,
    copied⟩

/-- The key's tag is accepted again and the allocator supplies a fresh vector. -/
theorem KeyCopied.allocate (h : KeyCopied script code signature key buffer ptr address array
    r s t) (args : CheckerArgs flags 0 array s.regs) (good : Spend.HasKeyShape key)
    (space : BeforeBuffer ptr address array signature key) (bound : signature.length ≤ 520) :
    ∃ c, Steps s c ∧ c.pc = coreRV64CheckECDSASignatureBase + 224 ∧
      c.regs 10 = signatureBuffer ∧ c.regs 21 = word signature.length ∧
      CheckerHeld s.regs c.regs ∧
      CheckerInputs 0 script code signature key buffer ptr address array r s.regs c.mem ∧
      Local s.mem c.mem ∧ Core.Heap.Fresh (retained ptr address array signature key)
        permissions.readable permissions.writable 0 0 signatureBuffer signature.length := by
  have pos := h.memory.inputs.store.signed
  have short := keyCopyLength good
  have keyBound : key.length ≤ 65 := by omega
  have mapped := h.memory.inputs.image.mapped h.memory.inputs.size
    (imageIndex coreRV64CheckECDSASignatureBase) (code := coreRV64CheckECDSASignature)
    rfl (by decide +kernel)
  have ex := executable .checkECDSA (by decide +kernel)
  obtain ⟨tag, rest, rfl⟩ : ∃ tag rest, key = tag :: rest := by
    cases key with
    | nil => simp at short
    | cons tag rest => exact ⟨tag, rest, rfl⟩
  obtain ⟨a, tests, pc, held, same⟩ := checkerRetest mapped ex h.held h.memory.bytes good
  rw [← h.pc] at tests
  have vector := h.memory.inputs.header
  have ptrSig : a.regs 9 = array := held.2.2.1.trans args.2.2.1
  rw [← same, ← ptrSig] at vector
  obtain ⟨call, path, entry, link, arg, len, liveAt, after⟩ :=
    checkerSignatureCall (tests.mapped mapped ex.2) ex held vector pos bound
  rw [← pc] at path
  rw [same] at after
  have writes : Framed t.mem call.mem deleteFrame 64 := by
    rw [after]
    exact fun _ _ gap => clearSignature_frame t.mem _ _ (gap.storeField 0 32 (by decide))
  obtain ⟨_, _, _, _, _, _, _, reply, _, _, _, fresh⟩ :=
    space.allocateSignature entry link liveAt.1.1 arg pos bound
  exact ⟨allocate call signatureBuffer, (h.path.append (tests.trans path)).trans
      (.reply (respond_kept reply)), link, rfl, len, liveAt, h.memory.low writes keyBound,
    h.confined.trans (.frame fun _ _ gap => writes _ _ (gap.storeField 0 64 (by decide))), fresh⟩

/-- The signature is copied after the key. -/
theorem KeyCopied.copySignature (h : KeyCopied script code signature key buffer ptr address array
    r s t) (args : CheckerArgs flags 0 array s.regs) (good : Spend.HasKeyShape key)
    (space : BeforeBuffer ptr address array signature key) (bound : signature.length ≤ 520) :
    ∃ out, SignatureCopied script code signature key buffer ptr address array r s out := by
  obtain ⟨call, path, site, dst, len, liveAt, ready, confined, fresh⟩ :=
    h.allocate args good space bound
  have pos := h.memory.inputs.store.signed
  have short := keyCopyLength good
  have keyBound : key.length ≤ 65 := by omega
  have ex := executable .checkECDSA (by decide +kernel)
  have code' := ready.inputs.image.mapped ready.inputs.size
    (imageIndex coreRV64CheckECDSASignatureBase) (code := coreRV64CheckECDSASignature)
    rfl (by decide +kernel)
  have vector' := ready.inputs.header
  have ptrSig' : call.regs 9 = array := liveAt.2.2.1.trans args.2.2.1
  rw [← ptrSig'] at vector'
  obtain ⟨u, run, pc₁, dest, src, count, one, held₁, mem₁⟩ :=
    checkerPrepare code' ex liveAt vector' dst len pos bound
  rw [← site] at run
  have writes₁ : Framed call.mem u.mem deleteFrame 64 := by
    rw [mem₁]
    exact fun _ _ gap => prepareSignature_frame call.mem _ _ _ (gap.storeField 0 32 (by decide))
  have pending := ready.low writes₁ keyBound
  have input := payloadInput pending.inputs.store bound
  obtain ⟨v, move, stop, live, copy⟩ := copyBytes pending.inputs.image
    pending.inputs.size pc₁ dest src count one held₁ pos bound input.read
    pending.inputs.signatureSpan fresh
  have wide : Local call.mem u.mem :=
    .frame fun _ _ gap => writes₁ _ _ (gap.storeField 0 64 (by decide))
  refine ⟨v, (path.append run).trans move, stop, live, ?_, ⟨?_, input.source.bound, ?_⟩,
      pending.fill bound keyBound fresh copy.1,
    (confined.trans wide).trans (.payload copy.1 (by omega))⟩
  · have frame := copy.1
    unfold Framed at frame
    have small : signature.length ≤ 784 := by omega
    simp (disch := exact bufferGap small (by decide)) only [SignatureFields, frame]
    rw [mem₁]
    simp (disch := decide) only [prepareSignature, store64, DisjointRead.read_field,
      Scan.read_eight, true_and]
  · have fit := fresh.2.2.2.1
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : signature.length < 2 ^ 64), Nat.mod_eq_of_lt fit]
  intro i hi
  rw [copy.2 i hi, input.source.contents i hi]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck
