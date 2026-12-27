import BtcLean.Impl.ISA.RV64.ConstructRun
import BtcLean.Impl.ISA.RV64.ExecuteLegacyCall
import BtcLean.Impl.ISA.RV64.ExecuteProofBranch
import BtcLean.Impl.ISA.RV64.ExecuteProofReturn
import BtcLean.Impl.ISA.RV64.ExecuteVerifierRoute
import BtcLean.Impl.ISA.RV64.OpCheckSigPaused
import BtcLean.Impl.ISA.RV64.OpCheckSigVerdict
import BtcLean.Impl.ISA.RV64.OpCheckSigVerifier

/-!
  # The RV64 CHECKSIG opcode calls the base verifier

  When the constructor succeeded, the opcode calls Verify on the interface
  value in its frame. The wrapper reads the tag and calls the method of the
  base verifier.

  Checked claims:
  * Every run from the call reaches the test of the result with the ECDSA
    verdict over the legacy signature hash of the script code.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.SigParse (Object)
open BtcLean.Impl.ISA.Spend.TxRead (count)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {a : StackArea}
  {c : Call} {flags : Script.Flags} {script sig key : List UInt8} {method : UInt8}
  {m : Memory} {spent : Nat} {s : State}

/-- A write elsewhere keeps the object. -/
private theorem object_after {w : Bool} {vm at_ b : Word} {q : SigParse.Args}
    {cur : SigParse.Cursor} {keyLen sigLen size n : Nat} {heap : Memory}
    (object : Object w vm q cur keyLen sigLen size method at_ m) (framed : Framed m heap b n)
    (away : DisjointRead b n at_ 288) : Object w vm q cur keyLen sigLen size method at_ heap := by
  obtain ⟨tag, r, fields, slots⟩ := object
  have first := away.field 0 1 (by decide)
  rw [show at_ + BitVec.ofNat 64 0 = at_ from BitVec.add_zero _] at first
  exact ⟨(framed _ _ first).trans tag, r, fields,
    SigParse.slots_kept slots framed (away.field 8 112 (by decide))⟩

/-- From the call of Verify to the test of its result. -/
theorem Paused.verify (paused : Paused p H S V E a c flags script sig key spent m s.mem)
    (frame : Frame p H S V E a c script sig key) (pc : s.pc = btcdRV64OpcodeCheckSigBase + 2032)
    (stack : s.regs 2 = a.sp) (thread : s.regs 27 = c.thread) (nil : s.regs 13 = 0)
    (object : Object false c.vm c.slices c.cur key.length sig.length script.length method
      (a.sp + word 432) s.mem)
    (parsed : key.length ≠ 32) (parses : Spend.Parses (script.drop c.cur.sep))
    (valid : c.index < count s.mem (c.vm + 8 + 8))
    (room : BaseVerify.callCost H S V (c.verify a.sp) (script.drop c.cur.sep) sig s.mem ≤
      H.room s.mem)
    (moves : Moves p lib) (alloc : Allocates p lib H) (make : Creates p lib H)
    (copies : Clone.Copies p lib H) (hashes : Digest.Hashes p lib H S)
    (checks : SigCache.Checks p lib H V) :
    Served p lib (fun t => t.pc = btcdRV64OpcodeCheckSigBase + 2054 ∧ t.regs 2 = a.sp ∧
      t.regs 27 = c.thread ∧ t.regs 11 = word sig.length ∧ t.regs 16 = c.vm ∧
      t.regs 10 &&& 0xff = BaseVerify.verdict key sig.dropLast
        (BaseVerify.signed (c.verify a.sp) (script.drop c.cur.sep) sig method s.mem) ∧
      Paused p H S V E a c flags script sig key
        (spent + BaseVerify.callCost H S V (c.verify a.sp) (script.drop c.cur.sep) sig s.mem)
        m t.mem) s := by
  have held := frame.place.held
  have deep := frame.deep
  have top := frame.top
  have floor := held.deep
  have opcode : (btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig) ∈ texts := .head _
  have wrapper : (btcdRV64SigVerifierVerifyBase, btcdRV64SigVerifierVerify) ∈ texts :=
    .tail _ (.head _)
  have call := callSigVerifier (r := s.regs) (paused.env.code _ opcode).2 (frame.code _ opcode)
    stack nil
  rw [← pc] at call
  refine Served.block call fun t ⟨tpc, tlink, tsp, tg, arg, tmem⟩ => ?_
  have code := paused.env.code _ wrapper
  have lined := frame.place.aligned
  have base : (a.sp - word 24).toNat = a.sp.toNat - 24 := StackArea.below_nat (by omega)
  have zero : a.sp - word 24 + 0#64 = a.sp - word 24 := BitVec.add_zero _
  have whole := (held.base held.write).1
  have next := callLegacyMethod (r := t.regs) (m := t.mem) (sp := a.sp - word 24)
    (by rw [tmem]; exact code.2) (frame.code _ wrapper)
    (by rw [tg, thread]; exact ⟨lined.2.1, paused.env.guard.mono fun _ h => h.read⟩)
    (by
      have bound := paused.env.bound
      rw [tmem, tg, thread, tsp]
      omega)
    (by rw [tsp]; exact (BitVec.sub_add_cancel _ _).symm)
    (by
      rw [zero]
      exact ⟨by omega, held.low held.write (by omega) (by omega)⟩)
    (by rw [zero]; exact held.apart_low (frame.text wrapper) (by omega) (by omega))
    (by
      rw [arg]
      exact ⟨Nat.mod_one _, held.high (off := 432) (n := 1) held.read (by omega)⟩)
    (by
      rw [zero, arg]
      intro i hi
      obtain rfl : i = 0 := by omega
      rw [show a.sp + 432 + BitVec.ofNat 64 0 = a.sp + word 432 from BitVec.add_zero _,
        BitVec.toNat_sub, base, BitVec.toNat_add, word, BitVec.toNat_ofNat]
      omega)
    (by rw [arg, tmem]; exact object.tag)
  rw [zero, ← tpc] at next
  refine Served.block next fun u ⟨upc, ulink, usp, ug, uarg, umem⟩ => ?_
  have framed : Framed s.mem u.mem (a.sp - word 24) 8 := fun x n away => by
    rw [umem, tmem]
    exact away.read_store _ _
  have saved : readLE u.mem (a.sp - word 24) 8 = btcdRV64OpcodeCheckSigBase + 2048 := by
    rw [umem, tlink]
    exact Scan.read_eight _ _ _
  have mine := paused.below frame framed (by omega) (by omega)
  have own : a.Step H 0 s.mem u.mem := .stack held fun x away => by
    have eq := framed.byte (a := x) (n := 1) (i := 0) (fun i hi => by
      obtain rfl : i = 0 := by omega
      rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero _]
      exact held.off_low away (by omega) (by omega)) (by decide)
    rwa [show x + word 0 = x from BitVec.add_zero _] at eq
  obtain ⟨body, ins, _⟩ := paused.env.tx_after (size := 0) own
  have cost : BaseVerify.callCost H S V (c.verify a.sp) (script.drop c.cur.sep) sig u.mem =
      BaseVerify.callCost H S V (c.verify a.sp) (script.drop c.cur.sep) sig s.mem :=
    congrArg (Removal.callCost H (script.drop c.cur.sep) sig + · + V.fee)
      (paused.env.tx_after own).2.2
  have msg : BaseVerify.signed (c.verify a.sp) (script.drop c.cur.sep) sig method u.mem =
      BaseVerify.signed (c.verify a.sp) (script.drop c.cur.sep) sig method s.mem := by
    unfold BaseVerify.signed
    rw [show Spend.TxRead.body u.mem ((c.verify a.sp).vm + 8) =
      Spend.TxRead.body s.mem ((c.verify a.sp).vm + 8) from body]
  have entry : BaseVerify.Entry (c.verify a.sp) u := {
    pc := upc
    back := ulink.trans (by rw [tpc]; rfl)
    stack := by
      rw [usp]
      change a.sp - word 24 = a.sp - word 184 + 160
      rw [show word 184 = word 24 + 160 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
    thread := by rw [ug, tg, thread]; rfl
    ptr := by
      rw [uarg, arg, BitVec.add_assoc]
      rfl }
  have there := object_after object framed (fun i hi => by
    rw [BitVec.toNat_sub, base, BitVec.toNat_add, BitVec.toNat_add, word, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega)
  refine (BaseVerify.verify_run entry (mine.env.verify frame there parsed) frame.verify parses
    (by rw [show (c.verify a.sp).vm = c.vm from rfl, ins]; exact valid)
    (by rw [cost]; exact room.trans (by have := own.grown.room; omega))
    moves alloc make copies hashes checks).bind fun w answer => ?_
  have inner : (a.callee 184 (240 + S.depth + V.depth) 176).Step H
      (BaseVerify.callCost H S V (c.verify a.sp) (script.drop c.cur.sep) sig s.mem)
      u.mem w.mem := by
    have step := answer.step
    rwa [cost] at step
  have last := mine.call frame inner (by omega) (by omega) fun i hi =>
    inner.above held mine.env.used (by omega) (by omega) (by omega)
  have frameAt : (c.verify a.sp).sp + word 160 = a.sp - word 24 := by
    change a.sp - word 184 + word 160 = _
    rw [show word 184 = word 24 + word 160 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have link : readLE w.mem (a.sp - word 24) 8 = btcdRV64OpcodeCheckSigBase + 2048 := by
    refine Eq.trans ?_ saved
    have eq := read_copied (dst := a.sp - word 24) (src := a.sp - word 24) (size := 8)
      (off := 0) (n := 8) (m := u.mem) (heap := w.mem) (fun i hi => by
        have eq := answer.link i hi
        rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← word, ← word, frameAt] at eq)
      (by decide)
    simpa [word] using eq
  have ret := proofLeaveWrapper (r := w.regs) (m := w.mem) (sp := a.sp - word 24)
    (last.env.code _ wrapper).2 (frame.code _ wrapper) (answer.stack.trans frameAt) link (by decide)
    ⟨by omega, held.low held.read (by omega) (by omega)⟩
  rw [show (⟨btcdRV64SigVerifierVerifyBase + 68, w.regs, w.mem⟩ : State) = w by
    rw [show btcdRV64SigVerifierVerifyBase + 68 = w.pc from answer.pc.symm]] at ret
  obtain ⟨_, v, path, _, jump, vpc, vsp, vg, vmem, bit⟩ := ret
  refine .code (path.tail jump) ?_
  have vtop : v.regs 2 = a.sp := vsp.trans (BitVec.sub_add_cancel _ _)
  have whole : Span p.readable a.sp 1104 := by
    simpa [word] using held.high (off := 0) (n := 1104) held.read (by omega)
  have done := proofReload (r := v.regs) (m := v.mem)
    (by rw [vmem]; exact (last.env.code _ opcode).2) (frame.code _ opcode)
    (by rw [vtop]; exact Spend.rvSlot whole lined.1 (by decide) (by decide) (by decide))
    (by rw [vtop]; exact Spend.rvSlot whole lined.1 (by decide) (by decide) (by decide))
  rw [← vpc] at done
  refine Served.block done fun x ⟨xpc, xsp, xg, xbit, xlen, xvm, xmem⟩ => .done ?_
  rw [vtop, vmem] at xlen xvm
  refine ⟨xpc, xsp.trans vtop, xg.trans (vg.trans answer.thread),
    xlen.trans last.slots.size, xvm.trans last.slots.engine, ?_, ?_⟩
  · rw [xbit, bit, ← msg]
    exact answer.bit
  rw [xmem, vmem]
  exact last

end BtcLean.Impl.ISA.RV64.OpCheckSig
