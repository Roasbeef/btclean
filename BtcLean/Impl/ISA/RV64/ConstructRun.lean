import BtcLean.Impl.ISA.RV64.ExecuteVerifierCall
import BtcLean.Impl.ISA.RV64.ExecuteVerifierExit
import BtcLean.Impl.ISA.RV64.ExecuteVerifierPublish
import BtcLean.Impl.ISA.RV64.ExecuteVerifierSpill
import BtcLean.Impl.ISA.RV64.ExecuteVerifierTest
import BtcLean.Impl.ISA.RV64.ExecuteVerifierTransfer
import BtcLean.Impl.ISA.RV64.ExecuteVerifierZero
import BtcLean.Impl.ISA.RV64.RecordRun

/-!
  # The RV64 constructor of the base verifier for any script

  NewBaseSigVerifier collects the fields of the verifier and writes a tagged
  object to the frame of its caller. The tag says that the object is a base
  verifier.

  Checked claims:
  * Every run writes the object with all fields, or returns the error of the
    parser.
  * Only the stack area and free heap memory change.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute

set_option maxRecDepth 32768

/-- A tagged base verifier in memory. -/
structure Object (vm : Word) (q : Args) (cur : Cursor) (keyLen sigLen size : Nat)
    (method : UInt8) (at_ : Word) (m : Memory) : Prop where
  /-- The tag of a base verifier. -/
  tag : readLE m at_ 1 = 1
  /-- The fields. -/
  fields : ∃ r, Fields vm q cur keyLen sigLen size method r ∧ VerifierSlots m (at_ + 8) r

/-- The state after the return of the constructor. -/
structure Built (p : Permissions) (H : GoHeap) (a : StackArea) (thread vm : Word) (q : Args)
    (cur : Cursor) (keyLen sigLen size : Nat) (method : UInt8) (answer : Parsed) (spent : Nat)
    (m : Memory) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = btcdRV64OpcodeCheckSigBase + 1728
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = a.sp + 288
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = thread
  /-- The verifier after success. -/
  object : answer = .ready →
    Object vm q cur keyLen sigLen size method (a.sp + 296) t.mem
  /-- The error value. -/
  issue : Issue p H answer (t.regs 10) (t.regs 11) m t.mem
  /-- Only the stack area changed, and at most the cost was taken from the
  heap. -/
  step : a.Step H spent m t.mem
  /-- The caller's own link is unchanged. -/
  link : readLE t.mem (a.sp + 288) 8 = readLE m (a.sp + 288) 8

/-- Writes to the two local records and to the result. -/
def Inside (a : StackArea) (m heap : Memory) : Prop :=
  ∀ x n, DisjointRead (a.sp + 64) 224 x n → DisjointRead (a.sp + 296) 288 x n →
    readLE heap x n = readLE m x n

/-- The frame while the constructor copies the fields. -/
structure Making (p : Permissions) (H : GoHeap) (a : StackArea) (thread vm : Word)
    (flags : Script.Flags) (spent : Nat) (m heap : Memory) : Prop where
  /-- The surroundings. -/
  world : World p H a thread vm flags heap
  /-- The saved link. -/
  link : readLE heap a.sp 8 = btcdRV64OpcodeCheckSigBase + 1728
  /-- The caller's own link. -/
  outer : readLE heap (a.sp + 288) 8 = readLE m (a.sp + 288) 8
  /-- Only the stack area changed, and at most the cost was taken from the
  heap. -/
  step : a.Step H spent m heap

variable {p : Permissions} {lib : Library} {H : GoHeap} {V : Service} {a : StackArea}
  {thread vm : Word} {flags : Script.Flags} {q : Args} {cur : Cursor}
  {sig key script : List UInt8} {method : UInt8} {m heap out : Memory}
  {spent more : Nat} {s t : State} {answer : Parsed} {tag value : Word}

/-- The low byte of a word. -/
theorem lowByte (m : Memory) (x : Word) : readLE m x 1 = readLE m x 8 &&& 0xff := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [readLE]

/-- These writes are a step that costs nothing. -/
theorem Inside.step (inside : Inside a heap out) (held : a.Held p H) (top : 616 ≤ a.top) :
    a.Step H 0 heap out := .stack held fun x away => by
  have one (off n : Nat) (fits : off + n ≤ 616) : DisjointRead (a.sp + word off) n x 1 :=
    fun i hi => by
      obtain rfl : i = 0 := by omega
      rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero _]
      exact held.off_high away (by omega)
  have eq := inside x 1 (one 64 224 (by decide)) (one 296 288 (by decide))
  rw [readByte, readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- These writes keep the frame. -/
theorem Making.local (making : Making p H a thread vm flags spent m heap)
    (place : Place p H a thread vm) (top : 616 ≤ a.top) (inside : Inside a heap out) :
    Making p H a thread vm flags spent m out := by
  have step := inside.step place.held top
  have base := inside (a.sp + 0) 8 (DisjointRead.atOffsets _ (by decide))
    (DisjointRead.atOffsets _ (by decide))
  rw [show a.sp + (0 : Word) = a.sp from BitVec.add_zero _] at base
  exact {
    world := making.world.after place step
    link := base.trans making.link
    outer := (inside _ 8 (DisjointRead.atOffsets _ (by decide))
      (DisjointRead.atOffsets _ (by decide))).trans making.outer
    step := making.step.trans step }

/-- A part of the local records. -/
theorem Inside.low {off : Nat} {n : Nat} (framed : Framed heap out (a.sp + word off) n)
    (fits : 64 ≤ off ∧ off + n ≤ 288) : Inside a heap out := fun x k low _ => by
  have part := low.storeField (off - 64) n (by omega)
  rw [show a.sp + 64 + BitVec.ofNat 64 (off - 64) = a.sp + word off by
    rw [BitVec.add_assoc, show (64 : Word) = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add,
      show 64 + (off - 64) = off by omega]] at part
  exact framed _ _ part

/-- A part of the result. -/
theorem Inside.high {off : Nat} {n : Nat} (framed : Framed heap out (a.sp + word off) n)
    (fits : 296 ≤ off ∧ off + n ≤ 584) : Inside a heap out := fun x k _ high => by
  have part := high.storeField (off - 296) n (by omega)
  rw [show a.sp + 296 + BitVec.ofNat 64 (off - 296) = a.sp + word off by
    rw [BitVec.add_assoc, show (296 : Word) = BitVec.ofNat 64 296 from rfl, ← BitVec.ofNat_add,
      show 296 + (off - 296) = off by omega]] at part
  exact framed _ _ part

/-- The slots of a record survive writes elsewhere. -/
theorem slots_kept {base b : Word} {n : Nat} {r : Nat → Word} (slots : VerifierSlots m base r)
    (framed : Framed m heap b n) (away : DisjointRead b n base 112) :
    VerifierSlots heap base r := by
  refine ⟨fun i hi => ?_, ?_⟩
  · exact (framed _ _ (away.field (8 * i) 8 (by omega))).trans (slots.1 i hi)
  rw [framed _ _ (away.field 104 4 (by decide))]
  exact slots.2

/-- From the return of the field collection to the return of the
constructor. -/
private theorem Making.publish
    (making : Making p H a thread vm flags spent m t.mem)
    (place : Place p H a thread vm) (top : 616 ≤ a.top) (used : a.Used H m)
    (pc : t.pc = btcdRV64NewBaseSigVerifierBase + 132) (stack : t.regs 2 = a.sp)
    (goroutine : t.regs 27 = thread) (test : t.regs 22 = 0 ↔ answer = .ready)
    (fields : answer = .ready →
      Fields vm q cur key.length sig.length script.length method t.regs)
    (issue : Issue p H answer (t.regs 22) (t.regs 23) m t.mem) :
    Served p lib (Built p H a thread vm q cur key.length sig.length script.length method answer
      spent m) t := by
  have mem : (btcdRV64NewBaseSigVerifierBase, btcdRV64NewBaseSigVerifier) ∈ texts :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have held := place.held
  have write : Span p.writable a.sp 616 := by
    simpa [word] using held.high (off := 0) (n := 616) held.write (by omega)
  have read : Span p.readable a.sp 616 := by
    simpa [word] using held.high (off := 0) (n := 616) held.read (by omega)
  have shorten {P : Word → Prop} (h : Span P a.sp 616) : Span P a.sp 584 :=
    ⟨by have := h.1; omega, fun i hi => h.2 i (by omega)⟩
  have safe := Deletion.codeApart (shorten write) (place.code _ mem).2
  have lined := place.aligned.1
  have lined' : (a.sp + 296).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.reduceToNat]
    omega
  let ok : Bool := t.regs 22 == 0
  have okay : t.regs 22 = 0 ↔ ok = true := by simp [ok]
  -- Spill the registers and copy them to the other local record.
  have one := verifierSpill (r := t.regs) (making.world.loaded _ mem).2 (place.code _ mem) safe
    (shorten write) lined stack
  rw [← pc] at one
  refine Served.block one fun u ⟨upc, umem, usp, ug, u6, u7, u22, u23⟩ => ?_
  have framed : Framed t.mem u.mem (a.sp + 176) 112 := umem ▸ saveVerifier_framed _ _ _
  have first := making.local place top (.low (off := 176) framed (by decide))
  have slots : VerifierSlots u.mem (a.sp + 176) t.regs := umem ▸ saveVerifier_slots _ _ _
  have two := verifierTransfer (r := u.regs) (first.world.loaded _ mem).2 (place.code _ mem) safe
    (shorten write) lined usp (shorten read) u7 u6
  rw [← upc] at two
  refine Served.block two fun v ⟨vpc, vmem, vsp, vg, v6, v22, v23⟩ => ?_
  have framed : Framed u.mem v.mem (a.sp + 64) 112 :=
    vmem ▸ copyVerifier_framed _ _ _ 14 (Nat.le_refl _)
  have second := first.local place top (.low (off := 64) framed (by decide))
  have slots : VerifierSlots v.mem (a.sp + 64) t.regs :=
    vmem ▸ slots.copied (DisjointRead.atOffsets _ (by decide))
  -- Test the error and clear the result.
  have three := verifierTest (r := v.regs) (second.world.loaded _ mem).2 (place.code _ mem) vsp v6
    ok (by rw [v22, u22]; exact okay)
  rw [← vpc] at three
  refine Served.block three fun w ⟨wpc, wmem, wsp, wg, w5, wend, w6, w22, w23⟩ => ?_
  rw [← wmem] at second slots
  have wide := (shorten write).field 296 288 (by decide)
  refine Served.block (zeroVerifierRegion (sp := a.sp + 296) (s := w)
    (second.world.loaded _ mem).2 (place.code _ mem) (safe.storeField 296 288 (by decide)) wide
    lined' ok wpc w5 wend)
    fun x ⟨xpc, xmem, xsp, xg, x6, _, x22, x23⟩ => ?_
  have framed : Framed w.mem x.mem (a.sp + 296) 288 :=
    xmem ▸ verifierBlank_framed _ _ 36 (Nat.le_refl _)
  have third := second.local place top (.high (off := 296) framed (by decide))
  have slots := slots_kept slots framed (DisjointRead.atOffsets _ (by decide))
  have link : DataAccess p.readable a.sp 8 := ⟨lined, by simpa using read.field 0 8 (by decide)⟩
  have thread_ : x.regs 27 = thread := xg.trans (wg.trans (vg.trans (ug.trans goroutine)))
  have whole : a.Step H 0 t.mem x.mem := by
    have one : a.Step H 0 t.mem u.mem :=
      (Inside.low (off := 176) (umem ▸ saveVerifier_framed _ _ _) (by decide)).step held top
    have two : a.Step H 0 u.mem v.mem :=
      (Inside.low (off := 64) (vmem ▸ copyVerifier_framed _ _ _ 14 (Nat.le_refl _))
        (by decide)).step held top
    have three : a.Step H 0 w.mem x.mem :=
      (Inside.high (off := 296) framed (by decide)).step held top
    rw [wmem] at three
    exact (one.trans two).trans three
  cases good : ok with
  | false =>
    have bad : answer ≠ .ready := fun h =>
      Bool.false_ne_true (good.symm.trans (okay.mp (test.mpr h)))
    rw [good, ite_eq_right (by decide)] at xpc
    have ret := verifierExit (r := x.regs) (third.world.loaded _ mem).2 (place.code _ mem) link
      third.link (xsp.trans wsp) false
    rw [← show x.pc = btcdRV64NewBaseSigVerifierBase + (if false = true then 548 else 350) from
      xpc] at ret
    obtain ⟨_, y, path, _, jump, ypc, ymem, ysp, yg, y10, y11⟩ := ret
    refine .code (path.tail jump) (.done ?_)
    exact {
      pc := ypc
      stack := ysp
      thread := yg.trans thread_
      object := fun h => absurd h bad
      issue := by
        rw [show y.regs 10 = t.regs 22 from y10.trans (x22.trans (w22.trans (v22.trans u22))),
          show y.regs 11 = t.regs 23 from y11.trans (x23.trans (w23.trans (v23.trans u23))), ymem]
        exact issue.after held used whole
      step := by rw [ymem]; exact third.step
      link := by rw [ymem]; exact third.outer }
  | true =>
    have ready := test.mp (okay.mpr good)
    rw [good, ite_eq_left rfl] at xpc
    have zero : readLE x.mem (a.sp + 296) 1 = 0 := by
      rw [lowByte, xmem]
      have eq := verifierBlank_word w.mem (a.sp + 296) 0 (by decide)
      rw [show a.sp + 296 + word (8 * 0) = a.sp + 296 from BitVec.add_zero _] at eq
      rw [eq]
      rfl
    have tag_ := verifierTag (r := x.regs) (third.world.loaded _ mem).2 (place.code _ mem) safe
      (shorten write) lined (xsp.trans wsp) (x6.trans (w6 good))
    rw [← xpc] at tag_
    refine Served.block tag_ fun y ⟨ypc, ymem, ysp, yg, y6, y7⟩ => ?_
    have framed : Framed x.mem y.mem (a.sp + 296) 288 := fun b n away => by
      rw [ymem]
      have part := away.storeField 0 1 (by decide)
      rw [show a.sp + 296 + BitVec.ofNat 64 0 = a.sp + 296 from BitVec.add_zero _] at part
      exact part.read_store _ _
    have fourth := third.local place top (.high (off := 296) framed (by decide))
    have slots := slots_kept slots framed (DisjointRead.atOffsets _ (by decide))
    have mark : readLE y.mem (a.sp + 296) 1 = 1 := by
      rw [ymem, readByte, storeLE]
      simp
    have five := verifierPublish (r := y.regs) (fourth.world.loaded _ mem).2 (place.code _ mem)
      safe (shorten write) lined ysp (shorten read) y6 y7
    rw [← ypc] at five
    refine Served.block five fun z ⟨zpc, zmem, zsp, zg, _, _, _⟩ => ?_
    have framed : Framed y.mem z.mem (a.sp + 304) 112 :=
      zmem ▸ copyVerifier_framed _ _ _ 14 (Nat.le_refl _)
    have last := fourth.local place top (.high (off := 304) framed (by decide))
    have final : VerifierSlots z.mem (a.sp + 304) t.regs :=
      zmem ▸ slots.copied (DisjointRead.atOffsets _ (by decide))
    have ret := verifierExit (r := z.regs) (last.world.loaded _ mem).2 (place.code _ mem) link
      last.link zsp true
    rw [← show z.pc = btcdRV64NewBaseSigVerifierBase + (if true = true then 548 else 350) from
      zpc] at ret
    obtain ⟨_, o, path, _, jump, opc, omem, osp, og, o10, o11⟩ := ret
    refine .code (path.tail jump) (.done ?_)
    exact {
      pc := opc
      stack := osp
      thread := og.trans (zg.trans (yg.trans thread_))
      object := fun _ => {
        tag := by
          rw [omem, framed _ _ (DisjointRead.atOffsets _ (by decide))]
          exact mark
        fields := ⟨t.regs, fields ready, by
          rw [omem, BitVec.add_assoc]
          exact final⟩ }
      issue := by
        rw [ready]
        exact ⟨o10, o11⟩
      step := by rw [omem]; exact last.step
      link := by rw [omem]; exact last.outer }

/-- Every run of the constructor writes the verifier or returns the error of
the parser. -/
theorem construct_run
    (start : Starting btcdRV64NewBaseSigVerifierBase (btcdRV64OpcodeCheckSigBase + 1728) a 288
      thread vm q key.length sig.length s)
    (inputs : Inputs p H V a thread vm flags q sig key s.mem) (place : Place p H a thread vm)
    (cursor : cur.At p H a vm script s.mem) (fits : cur.Fits script)
    (deep : 304 ≤ a.depth ∧ 256 + V.depth ≤ a.depth) (top : 616 ≤ a.top)
    (sizes : Sizes q sig key method) (room : parseCost H V ≤ H.room s.mem)
    (boxes : Boxes p lib H) (parses : Ecdsa.Parses p lib H V) :
    Served p lib (Built p H a thread vm q cur key.length sig.length script.length method
      (parsed flags sig key) (parseCost H V) s.mem) s := by
  have mem : (btcdRV64NewBaseSigVerifierBase, btcdRV64NewBaseSigVerifier) ∈ texts :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have held := place.held
  have bound := inputs.bound
  have used := inputs.used
  have write : Span p.writable a.sp 616 := by
    simpa [word] using held.high (off := 0) (n := 616) held.write (by omega)
  have high := write.1
  have plain (m : Memory) : readLE m (a.sp + 0) 8 = readLE m a.sp 8 :=
    congrArg (readLE m · 8) (BitVec.add_zero _)
  have run := callParser (r := s.regs) (inputs.loaded _ mem).2 (place.code _ mem)
    (Deletion.codeApart write (place.code _ mem).2) write place.aligned.1 start.stack
    (by
      rw [start.passed.goroutine]
      exact ⟨place.aligned.2.1, inputs.guard.mono fun _ h => h.read⟩)
    (by
      rw [start.passed.goroutine, BitVec.toNat_add]
      simp only [BitVec.reduceToNat]
      omega)
  rw [show (⟨btcdRV64NewBaseSigVerifierBase, s.regs, s.mem⟩ : State) = s by rw [← start.pc]] at run
  refine Served.block run fun t ⟨pc, link, sp, args, framed, back, _, _, outer⟩ => ?_
  have step : a.Step H 0 s.mem t.mem := framed_step (off := 0) (n := 616) held (by
    rw [show a.sp + word 0 = a.sp from BitVec.add_zero _]
    exact framed) (by omega)
  have first := inputs.after place step
  have call : Starting btcdRV64ParseBaseSigVerifierBase (btcdRV64NewBaseSigVerifierBase + 132)
      (a.callee 176 (a.depth - 176) 240) 176 thread vm q key.length sig.length t := {
    pc := pc
    link := link
    stack := sp.trans (BitVec.sub_add_cancel _ _).symm
    passed := start.passed.through args }
  refine (collect_run call (first.callee held (by omega) (by omega))
    (place.callee (by omega) (by omega) (by decide))
    ((cursor.after step).callee held (by omega) (by omega)) fits
    ⟨by change 128 ≤ a.depth - 176; omega, by change 80 + V.depth ≤ a.depth - 176; omega⟩
    (Nat.le_refl _) sizes (by have := step.grown.room; omega) boxes parses).bind fun u done => ?_
  have own := done.step.caller held (by omega) (by omega)
  have base : (a.callee 176 (a.depth - 176) 240).sp + 176 = a.sp := BitVec.sub_add_cancel _ _
  have saved := done.link
  rw [base] at saved
  have second := first.after place own
  have issue := done.issue.since step.grown
  refine Making.publish (spent := parseCost H V) {
    world := second.toWorld
    link := saved.trans ((plain _).symm.trans (back.trans start.link))
    outer := (above_read (off := 288) (width := 8) done.step held first.used (by omega) (by decide)
      (by omega)).trans outer
    step := by simpa using step.trans own } place top used done.pc (done.stack.trans base)
    done.thread ?_ done.fields issue
  cases out : parsed flags sig key with
  | encoding failure =>
    rw [out] at issue
    rw [issue.1]
    simp only [reduceCtorEq, iff_false]
    decide
  | malformed =>
    rw [out] at issue
    rw [issue.1]
    simp only [reduceCtorEq, iff_false]
    decide
  | ready =>
    rw [out] at issue
    simp [issue.1]

end BtcLean.Impl.ISA.RV64.SigParse
