import BtcLean.Impl.ISA.RV64.ConstructRun
import BtcLean.Impl.ISA.RV64.ExecuteVerifierResume
import BtcLean.Impl.ISA.RV64.OpCheckSigJudged
import BtcLean.Impl.ISA.RV64.OpCheckSigStart

/-!
  # The RV64 CHECKSIG opcode builds the base verifier

  The opcode calls the constructor and copies the returned object twice. The
  last copy is the receiver of the Verify call.

  Checked claims:
  * Every run after the pops of a filled signature reaches the test of the
    error value with the result that the parser rules give.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.SigParse (Object Sizes Issue parseCost construct_run)
open BtcLean.Impl.ISA.Spend (parsed)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {a : StackArea}
  {c : Call} {flags : Script.Flags} {script sig key : List UInt8} {method : UInt8} {m : Memory}
  {spent : Nat} {s : State}

private theorem low_byte (m : Memory) (x : Word) : (readLE m x 8).truncate 8 = m x := by
  simp only [readLE]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (disch := omega)

private theorem low_half (m : Memory) (x : Word) :
    (readLE m x 4).truncate 32 = (readLE m x 8).truncate 32 := by
  simp only [readLE]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (disch := omega)

/-- A copy of 36 words copies the object. -/
private theorem object_copied {w : Bool} {vm src dst : Word} {q : SigParse.Args}
    {cur : SigParse.Cursor} {keyLen sigLen size : Nat}
    (object : Object w vm q cur keyLen sigLen size method src m)
    (gap : DisjointRead dst 288 src 288) :
    Object w vm q cur keyLen sigLen size method dst (copyVerifier m src dst 36) := by
  obtain ⟨tag, r, fields, slots, last⟩ := object
  have at_ (i : Nat) (hi : i < 36) := copyVerifier_slot m 36 le_rfl gap i hi
  have first := at_ 0 (by decide)
  rw [show dst + word (8 * 0) = dst from BitVec.add_zero _,
    show src + word (8 * 0) = src from BitVec.add_zero _] at first
  have shift (b : Word) (i : Nat) : b + 8 + word (8 * i) = b + word (8 * (i + 1)) := by
    rw [BitVec.add_assoc, Nat.mul_succ, Nat.add_comm, word, word, BitVec.ofNat_add]
    rfl
  refine ⟨?_, r, fields, fun i hi => ?_, ?_⟩
  · rw [readByte, ← low_byte (copyVerifier m src dst 36) dst, first, low_byte, ← readByte]
    exact tag
  · rw [shift, at_ (i + 1) (by omega), ← shift]
    exact slots i hi
  rw [show 104 = 8 * 13 by decide, shift, low_half, at_ 14 (by decide), ← low_half, ← shift]
  exact last

/-- An unchanged word has unchanged bytes. -/
private theorem byte_kept {heap : Memory} {x : Word} (same : readLE heap x 8 = readLE m x 8)
    {i : Nat} (hi : i < 8) : heap (x + word i) = m (x + word i) := by
  have eq (m : Memory) : (readLE m x 8 >>> (8 * i)).truncate 8 = m (x + word i) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases i <;> interval_cases j <;> simp [readLE, word]
  rw [← eq heap, same, eq]

/-- From the end of the pops to the test of the constructor's error. -/
theorem Entry.judge (entry : Entry a.sp c sig.length s)
    (paused : Paused p H S V E a c flags script sig key 0 s.mem s.mem)
    (frame : Frame p H S V E a c script sig key) (last : sig.getLast? = some method)
    (room : parseCost H V ≤ H.room s.mem) (boxes : Boxes p lib H)
    (parses : Ecdsa.Parses p lib H V) :
    Served p lib (Judged p H S V E a c flags script sig key method (parsed flags sig key)
      (parseCost H V) s.mem) s := by
  have held := frame.place.held
  have deep := frame.deep
  have hash := frame.hash
  have top := frame.top
  have lined := frame.place.aligned
  have opcode : (btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig) ∈ texts := .head _
  have ex := frame.code _ opcode
  have filled : sig ≠ [] := by
    rintro rfl
    simp at last
  refine Served.block (entry.start paused frame filled) fun t ⟨start, first⟩ => ?_
  have used := first.env.used
  have built := construct_run start
    (first.env.toInputs.callee held (k := 288) (d := a.depth - 288) (n := 616) (by omega)
      (by omega))
    (frame.place.callee (by omega) (by omega) (by decide))
    (first.env.cursor.callee held (by omega) (by omega)) frame.fits
    (by change 304 ≤ a.depth - 288 ∧ 256 + V.depth ≤ a.depth - 288; omega) (le_refl 616)
    ⟨last, frame.limit, frame.caps⟩ (by have := first.step.grown.room; omega) boxes parses
  refine built.bind fun u built => ?_
  have back : (a.callee 288 (a.depth - 288) 616).sp + 288 = a.sp := BitVec.sub_add_cancel _ _
  have at_ : (a.callee 288 (a.depth - 288) 616).sp + 296 = a.sp + word 8 := by
    change (a.callee 288 (a.depth - 288) 616).sp + (288 + word 8) = _
    rw [← BitVec.add_assoc, back]
  have second := first.call frame built.step (by omega) (by omega) fun i hi => by
    have link := built.link
    rw [back] at link
    exact byte_kept link hi
  rw [Nat.zero_add] at second
  have write : Span p.writable a.sp 1104 := by
    simpa [word] using held.high (off := 0) (n := 1104) held.write (by omega)
  have read : Span p.readable a.sp 1104 := by
    simpa [word] using held.high (off := 0) (n := 1104) held.read (by omega)
  have safe : DisjointRead a.sp 1104 btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size := by
    simpa [word] using held.apart (off := 0) (n := 1104) (frame.text opcode) (by omega)
  refine Served.block (moveMaker false (second.env.code _ opcode).2 ex safe read write lined.1
    (built.pc.trans (makerBack_eq _)) (built.stack.trans back)) fun v ⟨vpc, vmem, vregs⟩ => ?_
  have vframed : Framed u.mem v.mem (a.sp + word 736) 288 := by
    rw [vmem]
    exact copyVerifier_span _ _ _ 36 36 le_rfl le_rfl
  have third := second.write frame vframed (by decide) (by decide)
  refine Served.block (moveMaker true (third.env.code _ opcode).2 ex safe read write lined.1
    vpc (vregs.1.trans (built.stack.trans back))) fun w ⟨wpc, wmem, wregs⟩ => ?_
  have wframed : Framed v.mem w.mem (a.sp + word 432) 288 := by
    rw [wmem]
    exact copyVerifier_span _ _ _ 36 36 le_rfl le_rfl
  have fourth := third.write frame wframed (by decide) (by decide)
  obtain ⟨w2, w27, _, w10, w11, _⟩ := vregs.trans wregs
  have issue : Issue p H (parsed flags sig key) (w.regs 10) (w.regs 11) s.mem w.mem := by
    rw [w10, w11]
    exact ((built.issue.since first.step.grown).after held paused.env.used
      (SigParse.framed_step held vframed (by omega))).after held paused.env.used
        (SigParse.framed_step held wframed (by omega))
  have test := inspectMaker (w := c.witness) (vm := c.vm) (r := w.regs) (m := w.mem)
    (fourth.env.code _ opcode).2 ex read lined.1 (w2.trans (built.stack.trans back))
    fourth.slots.engine (fourth.env.engine.mono fun _ h => h.read) lined.2.2 fourth.env.route.1
  rw [show moveAt c.witness 2 = w.pc from wpc.symm] at test
  refine Served.block test fun x ⟨xpc, xmem, x2, x27, _, _, x13, x14⟩ => .done {
    ready := fun ok => ?_
    failed := fun bad => ?_
    stack := x2
    thread := x27.trans (w27.trans built.thread)
    issue := by rw [x13, x14, xmem]; exact issue
    paused := by rw [xmem]; exact fourth }
  · have object := built.object ok
    rw [ok] at issue
    rw [at_] at object
    refine ⟨xpc.trans (by rw [show w.regs 10 = 0 from issue.1]; rfl), ?_⟩
    rw [xmem, wmem]
    refine object_copied ?_ (.atOffsets _ (by decide))
    rw [vmem]
    exact object_copied object (.atOffsets _ (by decide))
  refine xpc.trans ?_
  rw [ite_eq_right]
  intro nil
  rw [nil] at issue
  cases answer : parsed flags sig key with
  | encoding failure =>
    rw [answer] at issue
    exact absurd issue.1 (by decide)
  | malformed =>
    rw [answer] at issue
    exact absurd issue.1 (by decide)
  | ready => exact bad answer

end BtcLean.Impl.ISA.RV64.OpCheckSig
