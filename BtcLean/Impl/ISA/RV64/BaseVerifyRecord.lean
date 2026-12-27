import BtcLean.Impl.ISA.RV64.BaseVerifyPrepared

/-!
  # The RV64 base verifier calls CheckSignature

  The Verify method passes its verification record to CheckSignature.

  Checked claims:
  * Every run from the return of the hash call reaches CheckSignature with
    this record and with the signature cache of the engine.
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
  /-- The signature cache of the engine. -/
  cache : t.regs 10 = readLE t.mem (c.vm + 88) 8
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
    cache := by rw [vmem]; exact v10
    arg := v11.trans u5
    record := by rw [vmem]; exact record
    bytes := by rw [vmem]; exact ⟨at_.bytes.1, stored_after at_.bytes.2 at_.bytes.1 at_.own step⟩
    own := by rw [vmem]; exact at_.own.mono fun _ h => h.after step }

end BtcLean.Impl.ISA.RV64.BaseVerify
