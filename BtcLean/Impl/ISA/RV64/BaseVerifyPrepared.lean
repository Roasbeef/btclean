import BtcLean.Impl.ISA.RV64.ExecuteProofDer
import BtcLean.Impl.ISA.RV64.ExecuteProofDigest
import BtcLean.Impl.ISA.RV64.ExecuteProofSubmit
import BtcLean.Impl.ISA.RV64.BaseVerifyDigest

/-!
  # The verification record of the RV64 base verifier

  After the hash call, the Verify method builds a record with the key, the
  signature and the digest on its stack.

  Checked claims:
  * The record holds the three slices, and its tag selects ECDSA.
  * A run through the stores of the method leaves this record in memory.
-/

namespace BtcLean.Impl.ISA.RV64.BaseVerify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {c : Call}
  {code sig key msg : List UInt8} {method : UInt8} {m heap : Memory} {sp ptr : Word}
  {spent size width : Nat} {s t : State} {r : Nat → Word}

/-- The memory after the record is filled. -/
def prepared (m : Memory) (sp ptr : Word) (r : Nat → Word) : Memory :=
  let m := proofBlank m sp
  let m := proofCopy m sp 64 (ptr + 56)
  let m := proofCopy m sp 88 (ptr + 32)
  let m := proofCopy m sp 112 (ptr + 32)
  proofHash m sp r

/-- Only the record changed. -/
theorem prepared_frame : Framed m (prepared m sp ptr r) (sp + 56) 104 := by
  unfold prepared
  intro a n gap
  rw [proofHash_frame _ _ gap, proofCopy_frame (by decide) (by decide) _ _ gap,
    proofCopy_frame (by decide) (by decide) _ _ gap,
    proofCopy_frame (by decide) (by decide) _ _ gap, proofBlank_frame _ _ gap]

/-- What CheckSignature finds in the record. -/
structure Record (sp keyAt keyLen keyCap derAt derLen derCap msgAt msgLen msgCap : Word)
    (m : Memory) : Prop where
  /-- The tag selects ECDSA. -/
  tag : readLE m (sp + 56) 1 = 0
  /-- The key. -/
  key : readLE m (sp + 64) 8 = keyAt ∧ readLE m (sp + 72) 8 = keyLen ∧
    readLE m (sp + 80) 8 = keyCap
  /-- The signature without its hash type. -/
  der : readLE m (sp + 88) 8 = derAt ∧ readLE m (sp + 96) 8 = derLen ∧
    readLE m (sp + 104) 8 = derCap
  /-- The same slice as the signature for the cache. -/
  again : readLE m (sp + 112) 8 = derAt ∧ readLE m (sp + 120) 8 = derLen ∧
    readLE m (sp + 128) 8 = derCap
  /-- The digest. -/
  msg : readLE m (sp + 136) 8 = msgAt ∧ readLE m (sp + 144) 8 = msgLen ∧
    readLE m (sp + 152) 8 = msgCap

/-- One copied slice. -/
private theorem copy_words {off src : Word} (place : off = 64 ∨ off = 88 ∨ off = 112) :
    readLE (proofCopy m sp off src) (sp + off) 8 = readLE m src 8 ∧
      readLE (proofCopy m sp off src) (sp + (off + 8)) 8 = readLE m (src + 8) 8 ∧
      readLE (proofCopy m sp off src) (sp + (off + 16)) 8 = readLE m (src + 16) 8 := by
  rcases place with rfl | rfl | rfl <;>
    simp only [proofCopy, BitVec.reduceAdd] <;>
    refine ⟨Scan.read_eight _ _ _, ?_, ?_⟩ <;>
    repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
  all_goals exact Scan.read_eight _ _ _

/-- A later copy leaves an earlier field alone. -/
private theorem copy_skip (off at_ : Word) {src : Word} {n : Nat}
    (one : ∀ i : Fin n, 8 ≤ (at_ + BitVec.ofNat 64 i.val - (off + 8)).toNat)
    (two : ∀ i : Fin n, 8 ≤ (at_ + BitVec.ofNat 64 i.val - (off + 16)).toNat)
    (three : ∀ i : Fin n, 8 ≤ (at_ + BitVec.ofNat 64 i.val - off).toNat) :
    readLE (proofCopy m sp off src) (sp + at_) n = readLE m (sp + at_) n := by
  unfold proofCopy
  rw [DisjointRead.read_field _ _ _ _ _ _ _ three, DisjointRead.read_field _ _ _ _ _ _ _ two,
    DisjointRead.read_field _ _ _ _ _ _ _ one]

/-- The digest header leaves an earlier field alone. -/
private theorem hash_skip (at_ : Word) {n : Nat}
    (one : ∀ i : Fin n, 8 ≤ (at_ + BitVec.ofNat 64 i.val - 144).toNat)
    (two : ∀ i : Fin n, 8 ≤ (at_ + BitVec.ofNat 64 i.val - 152).toNat)
    (three : ∀ i : Fin n, 8 ≤ (at_ + BitVec.ofNat 64 i.val - 136).toNat) :
    readLE (proofHash m sp r) (sp + at_) n = readLE m (sp + at_) n := by
  unfold proofHash
  rw [DisjointRead.read_field _ _ _ _ _ _ _ three, DisjointRead.read_field _ _ _ _ _ _ _ two,
    DisjointRead.read_field _ _ _ _ _ _ _ one]

/-- The tag is zero. -/
private theorem blank_tag : readLE (proofBlank m sp) (sp + 56) 1 = 0 := by
  unfold proofBlank
  iterate 12 rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
  simp [readLE, storeLE]

/-- The filled record starts with the tag. -/
private theorem prepared_tag : readLE (prepared m sp ptr r) (sp + 56) 1 = 0 := by
  unfold prepared
  rw [hash_skip _ (by decide) (by decide) (by decide),
    copy_skip _ _ (by decide) (by decide) (by decide),
    copy_skip _ _ (by decide) (by decide) (by decide),
    copy_skip _ _ (by decide) (by decide) (by decide), blank_tag]

/-- The digest header. -/
private theorem hash_words : readLE (proofHash m sp r) (sp + 136) 8 = r 10 ∧
    readLE (proofHash m sp r) (sp + 144) 8 = r 11 ∧
    readLE (proofHash m sp r) (sp + 152) 8 = r 12 := by
  unfold proofHash
  refine ⟨Scan.read_eight _ _ _, ?_, ?_⟩
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
      DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact Scan.read_eight _ _ _
  rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
  exact Scan.read_eight _ _ _

/-- The filled record holds the fields of the receiver and the digest. -/
theorem prepared_record (apart : DisjointRead (sp + 56) 104 ptr 112) :
    Record sp (readLE m (ptr + 56) 8) (readLE m (ptr + 64) 8) (readLE m (ptr + 72) 8)
      (readLE m (ptr + 32) 8) (readLE m (ptr + 40) 8) (readLE m (ptr + 48) 8) (r 10) (r 11)
      (r 12) (prepared m sp ptr r) := by
  have blank (off : Nat) (fits : off + 8 ≤ 112) :
      readLE (proofBlank m sp) (ptr + BitVec.ofNat 64 off) 8 =
        readLE m (ptr + BitVec.ofNat 64 off) 8 :=
    proofBlank_frame _ _ (apart.field off 8 fits)
  have copied (off : Nat) (fits : off + 8 ≤ 112) :
      readLE (proofCopy (proofBlank m sp) sp 64 (ptr + 56)) (ptr + BitVec.ofNat 64 off) 8 =
        readLE m (ptr + BitVec.ofNat 64 off) 8 :=
    (proofCopy_frame (by decide) (by decide) _ _ (apart.field off 8 fits)).trans (blank off fits)
  have twice (off : Nat) (fits : off + 8 ≤ 112) :
      readLE (proofCopy (proofCopy (proofBlank m sp) sp 64 (ptr + 56)) sp 88 (ptr + 32))
        (ptr + BitVec.ofNat 64 off) 8 = readLE m (ptr + BitVec.ofNat 64 off) 8 :=
    (proofCopy_frame (by decide) (by decide) _ _ (apart.field off 8 fits)).trans (copied off fits)
  obtain ⟨k0, k1, k2⟩ := copy_words (m := proofBlank m sp) (sp := sp) (src := ptr + 56) (.inl rfl)
  obtain ⟨d0, d1, d2⟩ := copy_words (m := proofCopy (proofBlank m sp) sp 64 (ptr + 56)) (sp := sp)
    (src := ptr + 32) (.inr (.inl rfl))
  obtain ⟨e0, e1, e2⟩ := copy_words (m := proofCopy (proofCopy (proofBlank m sp) sp 64 (ptr + 56))
    sp 88 (ptr + 32)) (sp := sp) (src := ptr + 32) (.inr (.inr rfl))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at k0 k1 k2 d0 d1 d2 e0 e1 e2
  refine ⟨prepared_tag, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, hash_words⟩
  all_goals unfold prepared
  all_goals rw [hash_skip _ (by decide) (by decide) (by decide)]
  rotate_left 6
  · exact e0.trans (twice 32 (by decide))
  · exact e1.trans (twice 40 (by decide))
  · exact e2.trans (twice 48 (by decide))
  all_goals rw [copy_skip _ _ (by decide) (by decide) (by decide)]
  rotate_left 3
  · exact d0.trans (copied 32 (by decide))
  · exact d1.trans (copied 40 (by decide))
  · exact d2.trans (copied 48 (by decide))
  all_goals rw [copy_skip _ _ (by decide) (by decide) (by decide)]
  · exact k0.trans (blank 56 (by decide))
  · exact k1.trans (blank 64 (by decide))
  exact k2.trans (blank 72 (by decide))

/-- The method clears the record, copies the three slices and appends the
digest. -/
theorem fill (mapped : Mapped btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify m)
    (ex : TextAccess p btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify.size)
    (safe : DisjointRead sp 160 btcdRV64BaseSigVerifierVerifyBase
      btcdRV64BaseSigVerifierVerify.size)
    (write : Span p.writable sp 160) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (slot : DataAccess p.readable (sp + 168) 8) (saved : readLE m (sp + 168) 8 = ptr)
    (words : Span p.readable ptr 112) (align : ptr.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64BaseSigVerifierVerifyBase + 76, r, m⟩ (fun t =>
      t.pc = btcdRV64BaseSigVerifierVerifyBase + 196 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = sp + 56 ∧ t.regs 6 = ptr ∧ t.mem = prepared m sp ptr r) := by
  obtain ⟨a, one, apc, a2, a27, a5, a10, a11, a12, amem⟩ :=
    proofClear mapped ex safe write aligned stack
  have still : readLE a.mem (sp + 168) 8 = ptr := by
    rw [amem]
    exact (proofBlank_frame _ _ (DisjointRead.atOffsets sp (by decide))).trans saved
  obtain ⟨b, two, bpc, b2, b27, b5, b6, b10, b11, b12, bmem⟩ :=
    proofKey (one.mapped mapped ex.2) ex safe write aligned a2 slot still words align
  rw [← apc] at two
  have upto := one.trans two
  obtain ⟨d, three, dpc, d2, d27, d5, d6, d10, d11, d12, dmem⟩ :=
    proofDer (CheckedTrace.mapped upto mapped ex.2) ex safe write aligned b2 false b6 words align
  change CheckedTrace p ⟨btcdRV64BaseSigVerifierVerifyBase + 154, b.regs, b.mem⟩ d at three
  rw [← bpc] at three
  have upto := upto.trans three
  obtain ⟨e, four, epc, e2, e27, e5, e6, e10, e11, e12, emem⟩ :=
    proofDer (CheckedTrace.mapped upto mapped ex.2) ex safe write aligned d2 true d6 words align
  change CheckedTrace p ⟨btcdRV64BaseSigVerifierVerifyBase + 172, d.regs, d.mem⟩ e at four
  rw [← show d.pc = btcdRV64BaseSigVerifierVerifyBase + 172 from dpc] at four
  have upto := upto.trans four
  obtain ⟨f, five, fpc, f2, f27, f5, f6, _, _, _, fmem⟩ :=
    proofDigest (CheckedTrace.mapped upto mapped ex.2) ex safe write aligned e2
  rw [← show e.pc = btcdRV64BaseSigVerifierVerifyBase + 190 from epc] at five
  refine ⟨f, upto.trans five, fpc, f2, ?_, ?_, f6.trans e6, ?_⟩
  · rw [f27, e27, d27, b27, a27]
  · rw [f5, e5, d5, b5, a5]
  rw [fmem, emem, dmem, bmem, amem]
  unfold prepared proofHash
  rw [e10, e11, e12, d10, d11, d12, b10, b11, b12, a10, a11, a12]
  rfl

end BtcLean.Impl.ISA.RV64.BaseVerify
