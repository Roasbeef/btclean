import BtcLean.Impl.ISA.RV64.BaseVerifyHeld

/-!
  # The RV64 base verifier removes the signature from the script

  The Verify method first calls removeSignature with the script code and the
  whole signature of its receiver.

  Checked claims:
  * Every run from the entry reaches the end of this call with the script
    without the signature pushes.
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

end BtcLean.Impl.ISA.RV64.BaseVerify
