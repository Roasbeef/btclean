import BtcLean.Impl.ISA.RV64.ExecuteProofDer
import BtcLean.Impl.ISA.RV64.ExecuteProofDigest
import BtcLean.Impl.ISA.RV64.ExecuteProofSubmit
import BtcLean.Impl.ISA.RV64.BaseVerifyDigest

/-!
  # The RV64 base verifier fills its verification record

  After the hash call, the Verify method builds a record with the key, the
  signature and the digest, and calls CheckSignature.

  Checked claims:
  * The record holds the three slices, and its tag selects ECDSA.
  * Every run from the return of the hash call reaches CheckSignature with
    this record and with no signature cache.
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
  /-- The digest. -/
  msg : readLE m (sp + 136) 8 = msgAt ∧ readLE m (sp + 144) 8 = msgLen ∧
    readLE m (sp + 152) 8 = msgCap

/-- One copied slice. -/
private theorem copy_words (second : Bool) {src : Word} :
    let off : Word := if second then 88 else 64
    let heap := proofCopy m sp off src
    readLE heap (sp + off) 8 = readLE m src 8 ∧
      readLE heap (sp + (off + 8)) 8 = readLE m (src + 8) 8 ∧
      readLE heap (sp + (off + 16)) 8 = readLE m (src + 16) 8 := by
  cases second <;>
    simp only [Bool.false_eq_true, ↓reduceIte, proofCopy, BitVec.reduceAdd] <;>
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
  obtain ⟨k0, k1, k2⟩ := copy_words (m := proofBlank m sp) (sp := sp) (src := ptr + 56) false
  obtain ⟨d0, d1, d2⟩ := copy_words (m := proofCopy (proofBlank m sp) sp 64 (ptr + 56)) (sp := sp)
    (src := ptr + 32) true
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at k0 k1 k2
  simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at d0 d1 d2
  refine ⟨prepared_tag, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, hash_words⟩
  all_goals unfold prepared
  all_goals rw [hash_skip _ (by decide) (by decide) (by decide),
    copy_skip _ _ (by decide) (by decide) (by decide)]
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

/-- The state at the entry of CheckSignature. -/
structure Submitted (p : Permissions) (H : GoHeap) (S V : Service) (c : Call)
    (key der msg : List UInt8) (msgAt : Word) (spent : Nat) (m : Memory) (t : State) : Prop
    extends Held H S V c spent m t.mem where
  /-- Execution is at the first instruction. -/
  pc : t.pc = btcdRV64CheckSignatureBase
  /-- The return link. -/
  back : t.regs 1 = btcdRV64BaseSigVerifierVerifyBase + 210
  /-- The stack pointer. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine. -/
  thread : t.regs 27 = c.thread
  /-- There is no signature cache. -/
  cache : t.regs 10 = 0
  /-- The record. -/
  arg : t.regs 11 = c.sp + 56
  /-- Its contents. -/
  record : Record c.sp c.key (word key.length) (word c.keyCap) c.der (word der.length)
    (word c.derCap) msgAt 32 32 t.mem
  /-- The digest. -/
  bytes : msg.length = 32 ∧ Deletion.Stored msgAt msg t.mem
  /-- It stays in place. -/
  own : Span ((c.area S V).Input p H t.mem) msgAt 32

/-- A step keeps the bytes of an input. -/
theorem stored_after {a : StackArea} {b : Word} {bytes : List UInt8} {n : Nat}
    (stored : Deletion.Stored b bytes m) (size : bytes.length = n) (own : Span (a.Input p H m) b n)
    (step : a.Step H spent m heap) : Deletion.Stored b bytes heap := fun i hi =>
  (step.byte (own.2 i (by omega))).trans (stored i hi)

/-- From the return of the hash call to the entry of CheckSignature. -/
theorem Digested.submit (at_ : Digested p H S V c msg spent m t)
    (env : Env p H S V c code sig key method m) (frame : Frame p H S V c size width) :
    CheckedArrives p t (Submitted p H S V c key sig.dropLast msg (t.regs 10) spent m) := by
  have held := frame.held
  have text := frame.code (btcdRV64BaseSigVerifierVerifyBase, btcdRV64BaseSigVerifierVerify)
    (.head _)
  have write : Span p.writable c.sp 160 := by
    have part := (held.base held.write).field 0 160 (by change 160 ≤ 176; decide)
    rwa [show (c.area S V).sp + BitVec.ofNat 64 0 = c.sp from BitVec.add_zero _] at part
  have read : Span p.readable c.sp 176 := held.base held.read
  have here := env.after frame at_.step
  have fields := here.receiver
  have words := here.object.mono fun _ h => h.read
  have lined := frame.aligned
  have apart : DisjointRead (c.sp + 56) 104 c.ptr 112 :=
    held.apart (off := 56) (here.object.mono fun _ h => h.away) (by change 56 + 104 ≤ 176; decide)
  obtain ⟨u, path, upc, usp, ug, u5, u6, umem⟩ := fill (r := t.regs) (here.loaded _ (.head _)).2
    text (Deletion.codeApart write text.2) write lined.1 at_.stack
    (Spend.rvSlot read lined.1 (by decide) (by decide) (by decide)) at_.ptr words lined.2.1
  rw [← at_.pc] at path
  have record := prepared_record (r := t.regs) (m := t.mem) apart
  rw [← umem, fields.keyAt.1, fields.keyAt.2.1, fields.keyAt.2.2, fields.derAt.1,
    fields.derAt.2.1, fields.derAt.2.2, at_.size.1, at_.size.2] at record
  have writes (x : Word) (off : 104 ≤ (x - (c.sp + 56)).toNat) : u.mem x = t.mem x := by
    have near : DisjointRead (c.sp + 56) 104 x 1 := fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using off
    have byte := (prepared_frame (m := t.mem) (ptr := c.ptr) (r := t.regs)).byte near Nat.one_pos
    rw [← umem, show x + word 0 = x from BitVec.add_zero _] at byte
    exact byte
  have step : (c.area S V).Step H 0 t.mem u.mem := .stack held fun x off =>
    writes x (held.off_high (off := 56) off (by change 56 + 104 ≤ 176; decide))
  have next := at_.toHeld.after step fun i hi place => writes _ (by
    simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega)
  have env' := here.after frame step
  obtain ⟨v, call, vpc, link, vsp, vg, v10, v11, vmem⟩ := proofSubmit (vm := c.vm) (r := u.regs)
    (env'.loaded _ (.head _)).2 text u6
    ⟨lined.2.1, by simpa using words.field 0 8 (by decide)⟩ env'.receiver.engine
    ⟨by have := lined.2.2.1; have := env'.cache.1.1
        simp only [BitVec.toNat_add, BitVec.reduceToNat]; omega,
      env'.cache.1.mono fun _ h => h.read⟩
  rw [← upc] at call
  refine ⟨v, path.trans call, ?_⟩
  exact {
    toHeld := by rw [vmem]; exact next
    pc := vpc
    back := link
    stack := vsp.trans usp
    thread := (vg.trans ug).trans at_.thread
    cache := v10.trans env'.cache.2
    arg := v11.trans u5
    record := by rw [vmem]; exact record
    bytes := by rw [vmem]; exact ⟨at_.bytes.1, stored_after at_.bytes.2 at_.bytes.1 at_.own step⟩
    own := by rw [vmem]; exact at_.own.mono fun _ h => h.after step }

end BtcLean.Impl.ISA.RV64.BaseVerify
