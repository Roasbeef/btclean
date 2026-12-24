import BtcLean.Impl.ISA.RV64.VerifyScriptBadEncoding
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerHashEntry

/-!
  # The checker's memory for any script code

  CheckECDSASignature keeps a copy of the key and of the signature. It reads
  the caller's vectors and passes the script code on by reference.

  Checked claims:
  * Every earlier library reply is also a reply of the extended service.
  * Writes to the low frame and to the signature copy keep all inputs.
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

variable {r q : Nat → Word} {m heap out : Memory} {array version buffer ptr address base : Word}
  {flags : Flags} {script code signature key : List UInt8} {s t u w : State} {n : Nat}

variable [room : StackRoom (BitVec 64)]

omit room in
/-- None of the new requests was answered before, so the earlier replies stand. -/
theorem respond_kept (old : respond s = some t) : respondDelete s = some t := by
  have none₁ : ¬(s.pc = 0x5500 ∧ (s.regs 1 = coreRV64FindAndDeleteBase + 490 ∨
      s.regs 1 = coreRV64FindAndDeleteBase + 1010) ∧
      28 < (s.regs 10).toNat ∧ (s.regs 10).toNat ≤ 15000) := by
    rintro ⟨pc, link | link, _⟩ <;> rw [respond, pc, link] at old <;>
      simp (config := { decide := true }) at old
  have none₂ : ¬(s.pc = 0x5700 ∧ (s.regs 1 = coreRV64FindAndDeleteBase + 518 ∨
      s.regs 1 = coreRV64FindAndDeleteBase + 1034) ∧
      s.regs 10 = resultBuffer ∧ s.regs 11 = resultObject ∧ (s.regs 12).toNat ≤ 28) := by
    rintro ⟨pc, link | link, _⟩ <;> rw [respond, pc, link] at old <;>
      simp (config := { decide := true }) at old
  have none₃ : ¬(s.pc = reallocEntry ∧ (s.regs 1 = coreRV64FindAndDeleteBase + 432 ∨
      s.regs 1 = coreRV64FindAndDeleteBase + 874) ∧ s.regs 10 = resultBuffer ∧
      28 < (s.regs 11).toNat ∧ (s.regs 11).toNat ≤ 15000) := by
    rintro ⟨pc, _⟩
    rw [respond, pc] at old
    simp (config := { decide := true }) at old
  have none₄ : ¬(s.pc = 0x5600 ∧
      (s.regs 1 = coreRV64FindAndDeleteBase + 840 ∧ s.regs 10 = resultBuffer ∨
        s.regs 1 = coreRV64FindAndDeleteBase + 900 ∧ s.regs 10 = codeBuffer ∨
        s.regs 1 = coreRV64EvalCheckSigBase + 634 ∧ s.regs 10 = resultBuffer)) := by
    rintro ⟨pc, ⟨link, _⟩ | ⟨link, _⟩ | ⟨link, _⟩⟩ <;> rw [respond, pc, link] at old <;>
      simp (config := { decide := true }) at old
  rw [respondDelete, ite_eq_right none₁, ite_eq_right none₂, ite_eq_right none₃,
    ite_eq_right none₄]
  exact respondCode_of_respond old

/-- A call of the checker writes its frames and the signature's allocation. -/
def Local (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead 0x7000 1632 a k → DisjointRead signatureBuffer 784 a k →
    readLE heap a k = readLE m a k

omit room in
theorem Local.trans (h : Local m heap) (tail : Local heap out) : Local m out :=
  fun a k x y => (tail a k x y).trans (h a k x y)

omit room in
/-- The checker's frame lies in the interpreter's stack area. -/
theorem Local.frame (h : Framed m heap deleteFrame 224) : Local m heap :=
  fun a k x _ => h a k (x.storeField 1168 224 (by decide))

omit room in
/-- The signature copy fits its allocation. -/
theorem Local.payload (h : Framed m heap signatureBuffer n) (small : n ≤ 784) : Local m heap :=
  fun a k _ y => h a k (by simpa using y.storeField 0 n (by omega))

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The caller's inputs with the checker's saved registers and its key copy. -/
structure CheckerInputs (version : Word) (script code signature key : List UInt8)
    (buffer ptr address array : Word) (r q : Nat → Word) (m : Memory) : Prop where
  /-- The checker's saved registers and guard are intact. -/
  saved : CheckerSaved q m
  /-- The vectors, the script code and the helper's frame are intact. -/
  inputs : ScriptMemory version script code signature key buffer ptr address array r m
  /-- The local array holds the caller's key. -/
  bytes : Core.ScriptRange m checkedKey (checkedKey + word key.length) key

/-- Writes below the key copy keep everything the checker still needs. -/
theorem CheckerInputs.low (h : CheckerInputs version script code signature key buffer ptr address
    array r q m) (frame : Framed m heap deleteFrame 64) (bound : key.length ≤ 65) :
    CheckerInputs version script code signature key buffer ptr address array r q heap := by
  have inside : Framed m heap deleteFrame 224 :=
    fun _ _ gap => frame _ _ (gap.storeField 0 64 (by decide))
  refine ⟨?_, h.inputs.after (checkerInside inside) spareScratch, h.bytes.after ?_⟩
  · unfold Framed at frame
    simpa (disch := exact away (by decide)) only [CheckerSaved, frame] using h.saved
  have gap : DisjointRead deleteFrame 64 checkedKey 65 := away (by decide)
  exact fun _ hi => frame.byte gap (hi.trans_le bound)

/-- The caller's array supplies both loads of the key vector. -/
theorem ScriptMemory.keyHeader (h : ScriptMemory version script code signature key buffer ptr
    address array r m) : SignatureHeader m (array + 24) address key.length := by
  obtain ⟨contents, _, slots⟩ := h.store.contents
  have align : array.toNat % 8 = 0 := by have := slots.2.2.1; omega
  have read := slots.1.2.1
  have second := contents.tail.head.1
  have two := room.two
  refine ⟨second.1, second.2.1,
    Spend.rvSlot read align (by change 24 + 8 ≤ _; omega) (by decide) (by decide), ?_⟩
  rw [BitVec.add_assoc]
  exact Spend.rvSlot read align (by change 32 + 8 ≤ _; omega) (by decide) (by decide)

/-- The key's payload is readable and misses the caller's other data. -/
theorem ScriptMemory.keyInput (h : ScriptMemory version script code signature key buffer ptr
    address array r m) (pos : 0 < key.length) (bound : key.length ≤ 520) :
    PayloadInput m address key := by
  obtain ⟨contents, owned, _⟩ := h.store.contents
  have fresh := owned.tail.head pos
  have fits := fresh.2.2.2.1
  refine ⟨pos, fresh.1.2.1, ⟨?_, by omega, contents.tail.head.2⟩, ?_⟩
  · rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : key.length < 2 ^ 64), Nat.mod_eq_of_lt fits]
  exact fun _ _ span => (fresh.apart (span.mono fun _ hx => .inl hx)).flip

/-- The caller retains every byte of the signature. -/
theorem ScriptMemory.signatureSpan (h : ScriptMemory version script code signature key buffer ptr
    address array r m) : Span (retained ptr address array signature key) ptr signature.length := by
  have src := h.store.contents.2.1.span (ptr := ptr) (bytes := signature) (by simp)
  exact src.mono fun _ hx => .inl (Core.StackItems.mono (fun _ v => .inl v) hx)

/-- A copy into the signature's allocation keeps the caller's inputs. -/
theorem ScriptMemory.fill (h : ScriptMemory version script code signature key buffer ptr address
    array r m) (bound : n ≤ 520)
    (fresh : Core.Heap.Fresh (retained ptr address array signature key)
      permissions.readable permissions.writable 0 0 signatureBuffer n)
    (frame : Framed m heap signatureBuffer n) :
    ScriptMemory version script code signature key buffer ptr address array r heap := by
  have small : n ≤ 784 := by omega
  have keep : GrowthReads n m heap := fun _ _ _ _ gap => frame _ _ gap
  have gap : DisjointRead signatureBuffer n (heldData buffer code.length) code.length := by
    have := h.bound
    have low : signatureBuffer.toNat = 0x4600000 := rfl
    unfold heldData
    split
    · have : codeObject.toNat = 0x75a8 := rfl
      exact away (by omega)
    rcases h.place with eq | eq <;> subst eq
    · have : codeBuffer.toNat = 0x4700000 := rfl
      exact away (by omega)
    have : resultBuffer.toNat = 0x4800000 := rfl
    exact away (by omega)
  refine ⟨h.size, h.bound, h.place, ?_, (frame _ _ (bufferGap small (by decide))).trans h.guard,
    (frame _ _ (bufferGap small (by decide))).trans h.versioned,
    (frame _ _ (bufferGap small (by decide))).trans h.count,
    fun long => (frame _ _ (bufferGap small (by decide))).trans (h.pointer long),
    h.bytes.after fun _ hi => frame.byte gap hi, keep.store small fresh h.store,
    h.image.buffer frame small⟩
  unfold Framed at frame
  simpa (disch := exact bufferGap small (by decide)) only [CheckSaved, frame] using h.saved

/-- The same copy keeps the checker's own data. -/
theorem CheckerInputs.fill (h : CheckerInputs version script code signature key buffer ptr address
    array r q m) (bound : n ≤ 520) (keyBound : key.length ≤ 65)
    (fresh : Core.Heap.Fresh (retained ptr address array signature key)
      permissions.readable permissions.writable 0 0 signatureBuffer n)
    (frame : Framed m heap signatureBuffer n) :
    CheckerInputs version script code signature key buffer ptr address array r q heap := by
  have small : n ≤ 784 := by omega
  have gap : DisjointRead signatureBuffer n checkedKey 65 := bufferGap small (by decide)
  refine ⟨?_, h.inputs.fill bound fresh frame,
    h.bytes.after fun _ hi => frame.byte gap (hi.trans_le keyBound)⟩
  unfold Framed at frame
  simpa (disch := exact bufferGap small (by decide)) only [CheckerSaved, frame] using h.saved

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck
