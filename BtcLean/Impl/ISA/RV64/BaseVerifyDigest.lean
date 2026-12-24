import BtcLean.Impl.ISA.RV64.ExecuteLegacyDigestCall
import BtcLean.Impl.ISA.RV64.LegacyDigest
import BtcLean.Impl.ISA.RV64.RemovalRun
import BtcLean.Impl.ISA.RV64.BaseVerifySite
import BtcLean.Impl.ISA.Spend.DeletionParses

/-!
  # The RV64 base verifier computes its digest

  The first half of the Verify method removes the signature from the script
  code and hands the result to the legacy signature hash. The script code, the
  transaction, the input and the hash type are arbitrary.

  Checked claims:
  * Every run from the entry reaches the end of the hash call with the legacy
    signature hash of the script without the signature pushes.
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

/-- The registers at the entry of the method. -/
structure Entry (c : Call) (s : State) : Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = btcdRV64BaseSigVerifierVerifyBase
  /-- The return link. -/
  back : s.regs 1 = c.back
  /-- The caller's stack pointer. -/
  stack : s.regs 2 = c.sp + 160
  /-- The goroutine. -/
  thread : s.regs 27 = c.thread
  /-- The receiver. -/
  ptr : s.regs 10 = c.ptr

/-- What holds between the calls: the saved words are in the frame, and only
the stack area changed. -/
structure Held (H : GoHeap) (S V : Service) (c : Call) (spent : Nat) (m heap : Memory) :
    Prop where
  /-- The return link. -/
  link : readLE heap c.sp 8 = c.back
  /-- The receiver. -/
  ptr : readLE heap (c.sp + 168) 8 = c.ptr
  /-- The slot of the caller's own link is unchanged. -/
  caller : ∀ i < 8, heap (c.sp + word (160 + i)) = m (c.sp + word (160 + i))
  /-- Only the stack area changed, and at most the cost was taken from the
  heap. -/
  step : (c.area S V).Step H spent m heap

/-- A later step that spares the saved words keeps them. -/
theorem Held.after (held : Held H S V c spent m heap) (step : (c.area S V).Step H more heap base)
    (same : ∀ i < 176, i < 8 ∨ 160 ≤ i → base (c.sp + word i) = heap (c.sp + word i)) :
    Held H S V c (spent + more) m base where
  link := by
    have eq := Spend.read_same (a := c.sp) (size := 8) (off := 0) (count := 8)
      (fun i hi => same i (by omega) (.inl hi)) (Nat.le_refl 8)
    simpa [word] using eq.trans (by simpa [word] using held.link)
  ptr := by
    have eq := Spend.read_same (a := c.sp + word 168) (size := 8) (off := 0) (count := 8)
      (m := heap) (heap := base) (fun i hi => by
        rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
        exact same (168 + i) (by omega) (by omega)) (Nat.le_refl 8)
    exact (by simpa [word] using eq : readLE base (c.sp + 168) 8 = _).trans held.ptr
  caller i hi := (same (160 + i) (by omega) (by omega)).trans (held.caller i hi)
  step := held.step.trans step

private theorem main_text :
    (btcdRV64BaseSigVerifierVerifyBase, btcdRV64BaseSigVerifierVerify) ∈ texts := .head _

/-- The state after removeSignature. -/
structure Removed (p : Permissions) (H : GoHeap) (S V : Service) (c : Call)
    (result : List UInt8) (spent : Nat) (m : Memory) (t : State) : Prop
    extends Held H S V c spent m t.mem where
  /-- Execution is after the call. -/
  pc : t.pc = btcdRV64BaseSigVerifierVerifyBase + 54
  /-- The stack pointer. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine. -/
  thread : t.regs 27 = c.thread
  /-- The length of the script. -/
  len : t.regs 11 = word result.length
  /-- The bytes of the script. -/
  bytes : Deletion.Stored (t.regs 10) result t.mem
  /-- The capacity. -/
  room : ∃ cap, t.regs 12 = word cap ∧ result.length ≤ cap ∧ cap < 2 ^ 63
  /-- The script stays in place. -/
  own : Span ((c.area S V).Input p H t.mem) (t.regs 10) result.length

private theorem setup_step (frame : Frame p H S V c size width) (link : r 1 = c.back)
    (ptr : r 10 = c.ptr) : Held H S V c 0 m (removalSetup m c.sp r) := by
  have writes : Changes [(c.sp, 8), (c.sp + 168, 8)] m (removalSetup m c.sp r) := by
    have one := Changes.store (rs := [(c.sp, 8), (c.sp + 168, 8)]) (width := 8) (off := 0)
      (.head _) (by decide) (rfl : c.sp + 0 = _) m (r 1)
    have two := Changes.store (rs := [(c.sp, 8), (c.sp + 168, 8)]) (width := 8) (off := 0)
      (.tail _ (.head _)) (by decide) (BitVec.add_zero _).symm (storeLE 8 m (c.sp + 0) (r 1))
      (r 10)
    exact one.trans two
  exact {
    link := by
      have first : readLE (removalSetup m c.sp r) (c.sp + 0) 8 = c.back := by
        unfold removalSetup
        rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
        exact (Scan.read_eight _ _ _).trans link
      rwa [show c.sp + (0 : Word) = c.sp from BitVec.add_zero _] at first
    ptr := (Scan.read_eight _ _ _).trans ptr
    caller := fun i hi => writes _ fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;>
        simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
          BitVec.reduceToNat] <;> omega
    step := .stack frame.held fun x off => writes x fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact frame.held.off_base off (by change 8 ≤ 176; decide)
      exact frame.held.off_high (off := 168) (n := 8) off (by change 168 + 8 ≤ 176; decide) }

/-- From the entry to the return of removeSignature. -/
theorem Entry.remove (entry : Entry c s) (env : Env p H S V c code sig key method s.mem)
    (frame : Frame p H S V c code.length sig.length)
    (room : Removal.callCost H code sig ≤ H.room s.mem) (moves : Moves p lib)
    (alloc : Allocates p lib H) :
    Served p lib (Removed p H S V c (findAndDelete code (pushEncoding sig))
      (Removal.callCost H code sig) s.mem) s := by
  have held := frame.held
  have low : H.floor + (240 + S.depth + V.depth) ≤ c.sp.toNat := held.deep
  have text := frame.code _ main_text
  have write : Span p.writable c.sp 176 := held.base held.write
  have top := write.1
  have bound := env.bound
  have fields : Span ((c.area S V).Input p H s.mem) c.ptr 104 := by
    simpa using env.object.field 0 104 (by decide)
  obtain ⟨u, path, upc, link, usp, ug, umem, script, needle⟩ :=
    callRemoval (sp := c.sp) (r := s.regs) (env.loaded _ main_text).2 text
      (by rw [entry.thread]; exact ⟨frame.aligned.2.2.2, env.guard.mono fun _ h => h.read⟩)
      (by
        rw [entry.thread, entry.stack, BitVec.add_assoc, BitVec.toNat_add]
        simp only [BitVec.reduceNeg, BitVec.reduceAdd, BitVec.reduceToNat]
        omega)
      entry.stack write frame.aligned.1 (Deletion.codeApart write text.2)
      (by rw [entry.ptr]; exact fields.mono fun _ h => h.read)
      (by rw [entry.ptr]; exact frame.aligned.2.1)
      (by
        rw [entry.ptr]
        have apart := held.apart (off := 0) (n := 176) (k := 104)
          (fields.mono fun _ h => h.away) (Nat.le_refl _)
        rwa [show (c.area S V).sp + word 0 = c.sp from BitVec.add_zero _] at apart)
  rw [← entry.pc] at path
  refine .code path ?_
  have ready := setup_step (S := S) (V := V) (m := s.mem) frame entry.back entry.ptr
  rw [← umem] at ready
  have here := env.after frame ready.step
  rw [entry.ptr] at script needle
  have fields := env.receiver
  simp only [NewEngine.SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at script needle
  have ask : Removal.Entry c.removal code sig u := {
    pc := upc
    back := link
    stack := usp.trans (BitVec.sub_add_cancel _ _).symm
    thread := ug.trans entry.thread
    slice := ⟨script.1.symm.trans fields.scriptAt.1, script.2.1.symm.trans fields.scriptAt.2.1,
      script.2.2.symm.trans fields.scriptAt.2.2⟩
    needle := ⟨needle.1.symm.trans fields.sigAt.1, needle.2.1.symm.trans fields.sigAt.2⟩ }
  refine (Removal.removeSignature_run ask (here.removal frame) frame.removal
    (by have := ready.step.grown.room; omega) moves alloc).mono fun t done => ?_
  obtain ⟨deep, fits⟩ := c.removal_fits S V frame.deep
  have step : (c.area S V).Step H (Removal.callCost H code sig) u.mem t.mem :=
    done.step.caller held deep fits
  have same : ∀ i < 176, i < 8 ∨ 160 ≤ i → t.mem (c.sp + word i) = u.mem (c.sp + word i) := by
    intro i hi place
    rcases place with first | last
    · have eq := done.link i first
      rw [show c.removal.sp + word (56 + i) = c.sp + word i by
        change c.sp - word 56 + word (56 + i) = _
        rw [word, word, word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at eq
      exact eq
    exact done.step.above held here.used deep (by omega) hi
  have kept := ready.after step same
  rw [Nat.zero_add] at kept
  exact {
    toHeld := kept
    pc := done.pc
    stack := done.stack.trans (BitVec.sub_add_cancel _ _)
    thread := done.thread
    len := done.len
    bytes := done.bytes
    room := done.room
    own := ⟨done.own.1, fun i hi => by
      have byte := done.own.2 i hi
      rcases done.origin with here' | free
      · rw [here']
        exact (here.scriptAt.1.2 i (hi.trans_le done.short)).after step
      have free := free i hi
      exact ⟨byte.read, here.used.free_off held free,
        GoHeap.fresh_safe here.used.whole free byte.safe.live⟩⟩ }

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
