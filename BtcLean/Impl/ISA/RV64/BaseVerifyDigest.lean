import BtcLean.Impl.ISA.RV64.BaseVerifyRemoved

/-!
  # The RV64 base verifier computes its digest

  After it removed the signature from the script code, the Verify method hands
  the result to the legacy signature hash. The script code, the transaction,
  the input and the hash type are arbitrary.

  Checked claims:
  * Every run from the end of the removal reaches the end of the hash call
    with the legacy signature hash of the script without the signature pushes.
  * The saved return link, the saved receiver and the caller's own link slot
    keep their values.
-/

namespace BtcLean.Impl.ISA.RV64.BaseVerify

open BtcLean.Script (pushEncoding findAndDelete)
open BtcLean.Script.Sighash (legacyBody)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (callRemoval callLegacyDigest removalSetup)
open BtcLean.Impl.ISA.Spend.TxRead (count)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {c : Call}
  {code sig key result : List UInt8} {method : UInt8} {m heap base : Memory}
  {spent more size width : Nat} {s t : State} {r : Nat → Word}

/-- The state after the hash call. -/
structure Digested (p : Permissions) (H : GoHeap) (S V : Service) (c : Call)
    (msg : List UInt8) (spent : Nat) (m : Memory) (t : State) : Prop
    extends Held H S V c spent m t.mem where
  /-- Execution is after the call. -/
  pc : t.pc = btcdRV64BaseSigVerifierVerifyBase + 76
  /-- The stack pointer. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine. -/
  thread : t.regs 27 = c.thread
  /-- The digest has 32 bytes and no spare capacity. -/
  size : t.regs 11 = 32 ∧ t.regs 12 = 32
  /-- Its bytes. -/
  bytes : msg.length = 32 ∧ Deletion.Stored (t.regs 10) msg t.mem
  /-- It stays in place. -/
  own : Span ((c.area S V).Input p H t.mem) (t.regs 10) 32

/-- A decoded list lies at its address. -/
private theorem stored_of {src len : Word} {bytes : List UInt8}
    (value : ShaReply.argument m src len = bytes) : Deletion.Stored src bytes m := by
  intro i hi
  subst value
  simp [ShaReply.argument]

/-- The decoded transaction and what its copy takes stay the same. -/
theorem Env.tx_after (env : Env p H S V c code sig key method m)
    (step : (c.area S V).Step H spent m heap) :
    Spend.TxRead.body heap (c.vm + 8) = Spend.TxRead.body m (c.vm + 8) ∧
      count heap (c.vm + 8 + 8) = count m (c.vm + 8 + 8) ∧
      Legacy.callCost H S size heap (c.vm + 8) = Legacy.callCost H S size m (c.vm + 8) := by
  have ins : count heap (c.vm + 8 + 8) = count m (c.vm + 8 + 8) := by
    rw [count, count, BitVec.add_assoc]
    exact congrArg _ (step.read (env.tx.header.field 16 8 (by decide)))
  have outs : count heap (c.vm + 8 + 32) = count m (c.vm + 8 + 32) := by
    rw [count, count, BitVec.add_assoc]
    exact congrArg _ (step.read (env.tx.header.field 40 8 (by decide)))
  refine ⟨env.tx.body fun _ => step.byte, ins, ?_⟩
  rw [Legacy.callCost, Legacy.callCost, Clone.cost, Clone.cost, ins, outs]

/-- From the return of removeSignature to the return of the hash call. -/
theorem Removed.digest (at_ : Removed p H S V c result spent m t)
    (env : Env p H S V c code sig key method m)
    (frame : Frame p H S V c code.length sig.length) (short : result.length ≤ code.length)
    (parses : Spend.Parses result) (valid : c.index < count m (c.vm + 8 + 8))
    (room : spent + Legacy.callCost H S result.length m (c.vm + 8) ≤ H.room m)
    (moves : Moves p lib) (alloc : Allocates p lib H) (make : Creates p lib H)
    (copies : Clone.Copies p lib H) (hashes : Digest.Hashes p lib H S) :
    Served p lib (Digested p H S V c
      (legacyBody result (Spend.TxRead.body m (c.vm + 8)) c.index method.toUInt32).val
      (spent + Legacy.callCost H S result.length m (c.vm + 8)) m) t := by
  have held := frame.held
  have low : H.floor + (240 + S.depth + V.depth) ≤ c.sp.toNat := held.deep
  have text := frame.code _ main_text
  have read : Span p.readable c.sp 176 := held.base held.read
  have top := read.1
  have here := env.after frame at_.step
  obtain ⟨body, ins, cost⟩ := env.tx_after (size := result.length) at_.step
  have fields := here.receiver
  have words := here.object.mono fun _ h => h.read
  obtain ⟨u, path, upc, link, usp, ug, umem, u10, u11, u12, u13, u14, u15⟩ :=
    callLegacyDigest (r := t.regs) (ptr := c.ptr) (vm := c.vm) (here.loaded _ main_text).2 text
      (by rw [at_.stack]
          exact Spend.rvSlot read frame.aligned.1 (by decide) (by decide) (by decide))
      ⟨by have := frame.aligned.2.1; have := words.1
          simp only [BitVec.toNat_add, BitVec.reduceToNat]; omega,
        words.field 104 4 (by decide)⟩
      ⟨frame.aligned.2.1, by simpa using words.field 0 8 (by decide)⟩
      ⟨by have := frame.aligned.2.2.1; have := here.index.1.1
          simp only [BitVec.toNat_add, BitVec.reduceToNat]; omega,
        here.index.1.mono fun _ h => h.read⟩
      (by rw [at_.stack]; exact at_.ptr) fields.engine
  rw [← at_.pc] at path
  refine .code path ?_
  obtain ⟨cap, width, fit, wide⟩ := at_.room
  have ask : Legacy.Entry (c.legacy (t.regs 10) cap) result method u := {
    pc := upc
    back := link
    stack := (usp.trans at_.stack).trans (BitVec.sub_add_cancel _ _).symm
    thread := ug.trans at_.thread
    slice := ⟨u10, u11.trans at_.len, u12.trans width⟩
    kind := by
      rw [u13, fields.method]
      bv_decide
    tx := u14
    index := u15.trans here.index.2 }
  have own := at_.own
  have bytes := at_.bytes
  rw [← umem] at here own bytes body ins cost
  have small := frame.small
  refine (Legacy.calcSignatureHash_run ask (here.legacy frame own bytes)
    (frame.legacy ⟨fit, wide⟩ (by omega)) parses (by
      change c.index < count u.mem (c.vm + 8 + 8)
      rw [ins]
      exact valid) (by
      change Legacy.callCost H S result.length u.mem (c.vm + 8) ≤ _
      rw [cost, umem]
      have := at_.step.grown.room
      omega) moves alloc make copies hashes).mono fun v done => ?_
  have base : (c.legacy (t.regs 10) cap).sp + 240 = c.sp := BitVec.sub_add_cancel _ _
  have shift : (c.legacy (t.regs 10) cap).sp + 248 = c.sp + 8 := by
    change c.sp - word 240 + 248 = c.sp + 8
    rw [show (248 : Word) = 240 + 8 by decide, ← BitVec.add_assoc]
    exact congrArg (· + 8) (BitVec.sub_add_cancel _ _)
  have grown := done.grown
  change H.Grown (Legacy.callCost H S result.length u.mem (c.vm + 8)) _ _ at grown
  rw [cost] at grown
  have step : (c.area S V).Step H (Legacy.callCost H S result.length m (c.vm + 8)) u.mem v.mem :=
    ⟨grown, fun x safe off => done.kept x (by rw [base]; exact safe) (by
      rw [shift]
      exact held.off_high (off := 8) (n := 48) off (by change 8 + 48 ≤ 176; decide))⟩
  have still := at_.toHeld
  rw [← umem] at still
  exact {
    toHeld := still.after step fun i hi place =>
      done.kept _ (by rw [base]; exact here.used.area.2 i hi) (by
        rw [shift]
        simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
          BitVec.reduceToNat]
        omega)
    pc := done.pc
    stack := done.stack.trans base
    thread := done.thread
    size := done.size
    bytes := by
      have value := done.digest
      rw [show (c.legacy (t.regs 10) cap).tx = c.vm + 8 from rfl, body] at value
      exact ⟨(legacyBody result _ c.index method.toUInt32).2, stored_of value⟩
    own := ⟨done.read.1, fun i hi => ⟨done.read.2 i hi, here.used.free_off held (done.fresh i hi),
      GoHeap.fresh_safe here.used.whole (done.fresh i hi) (done.live i hi)⟩⟩ }

end BtcLean.Impl.ISA.RV64.BaseVerify
