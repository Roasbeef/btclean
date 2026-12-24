import BtcLean.Impl.ISA.RV64.ExecuteDerRecord
import BtcLean.Impl.ISA.RV64.ExecuteParseSlice
import BtcLean.Impl.ISA.RV64.ExecuteParserSaved
import BtcLean.Impl.ISA.RV64.ExecuteRecordClear
import BtcLean.Impl.ISA.RV64.ExecuteRecordFill
import BtcLean.Impl.ISA.RV64.ExecuteRecordReturn
import BtcLean.Impl.ISA.RV64.ParserRun

/-!
  # The fields of the RV64 base verifier for any script

  ParseBaseSigVerifier calls the signature parser and then collects the fields
  of the verifier: the engine, the signature with and without its hash type,
  the key, the hash type and the script code. The script code is the script
  that the engine runs, without the bytes up to the last executed
  OP_CODESEPARATOR.

  Checked claims:
  * Every run returns these fields, or the error of the parser.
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

/-- The script that the engine runs, and how far it may reach back. -/
structure Cursor where
  /-- The engine's array of script slices. -/
  table : Word
  /-- The number of scripts. -/
  count : Nat
  /-- The current script. -/
  index : Nat
  /-- The first byte of the current script. -/
  text : Word
  /-- The capacity of its slice. -/
  cap : Nat
  /-- The offset after the last executed OP_CODESEPARATOR. -/
  sep : Nat

/-- The first byte of the script code. Go keeps the pointer when no capacity
is left. -/
def Cursor.src (cur : Cursor) : Word :=
  if cur.sep = cur.cap then cur.text else cur.text + word cur.sep

/-- The slice record of the current script. -/
def Cursor.record (cur : Cursor) : Word := cur.table + word cur.index * 24

/-- The facts about the current script that do not depend on the memory. -/
structure Cursor.Fits (cur : Cursor) (script : List UInt8) : Prop where
  /-- The current script exists. -/
  inside : cur.index < cur.count ∧ cur.count < 2 ^ 63
  /-- The slice record is aligned. -/
  aligned : cur.record.toNat % 8 = 0
  /-- The script fits its capacity, which is a valid Go slice capacity. -/
  room : script.length ≤ cur.cap ∧ cur.cap < 2 ^ 63
  /-- The separator lies inside the script. -/
  cut : cur.sep ≤ script.length

/-- The fields of the engine that give the script code. -/
structure Cursor.At (cur : Cursor) (p : Permissions) (H : GoHeap) (a : StackArea) (vm : Word)
    (script : List UInt8) (m : Memory) : Prop where
  /-- The fields can be read. -/
  fields : Span (a.Input p H m) (vm + 128) 48
  /-- The array of scripts. -/
  scripts : readLE m (vm + 128) 8 = cur.table ∧ readLE m (vm + 136) 8 = word cur.count
  /-- The current script and the last separator. -/
  place : readLE m (vm + 152) 8 = word cur.index ∧ readLE m (vm + 168) 8 = word cur.sep
  /-- The slice record can be read. -/
  span : Span (a.Input p H m) cur.record 24
  /-- Its words. -/
  slice : readLE m cur.record 8 = cur.text ∧ readLE m (cur.record + 8) 8 = word script.length ∧
    readLE m (cur.record + 16) 8 = word cur.cap
  /-- The bytes of the script. -/
  bytes : Bytes p H a m cur.text script

variable {p : Permissions} {lib : Library} {H : GoHeap} {V : Service} {a : StackArea}
  {thread vm : Word} {flags : Script.Flags} {q : Args} {cur : Cursor}
  {sig key script : List UInt8} {method : UInt8} {m heap out : Memory}
  {spent more k d n off width : Nat} {s t : State} {answer : Parsed} {tag value : Word}

/-- The facts pass to a callee. -/
theorem Cursor.At.callee (h : cur.At p H a vm script m) (held : a.Held p H)
    (deep : k + d ≤ a.depth) (fits : n ≤ k + a.top) :
    cur.At p H (a.callee k d n) vm script m where
  fields := h.fields.mono fun _ h => h.callee held deep fits
  scripts := h.scripts
  place := h.place
  span := h.span.mono fun _ h => h.callee held deep fits
  slice := h.slice
  bytes := h.bytes.callee held deep fits

/-- Every step keeps the facts. -/
theorem Cursor.At.after (h : cur.At p H a vm script m) (step : a.Step H spent m heap) :
    cur.At p H a vm script heap := by
  have field (off : Nat) (fits : off + 8 ≤ 48) :
      readLE heap (vm + (128 + BitVec.ofNat 64 off)) 8 =
        readLE m (vm + (128 + BitVec.ofNat 64 off)) 8 := by
    rw [← BitVec.add_assoc]
    exact step.read (h.fields.field off 8 fits)
  have entry (off : Nat) (fits : off + 8 ≤ 24) := step.read (h.span.field off 8 fits)
  have first := entry 0 (by decide)
  rw [show cur.record + BitVec.ofNat 64 0 = cur.record from BitVec.add_zero _] at first
  exact {
    fields := h.fields.mono fun _ h => h.after step
    scripts := ⟨(field 0 (by decide)).trans h.scripts.1, (field 8 (by decide)).trans h.scripts.2⟩
    place := ⟨(field 24 (by decide)).trans h.place.1, (field 40 (by decide)).trans h.place.2⟩
    span := h.span.mono fun _ h => h.after step
    slice := ⟨first.trans h.slice.1, (entry 8 (by decide)).trans h.slice.2.1,
      (entry 16 (by decide)).trans h.slice.2.2⟩
    bytes := h.bytes.after step }

/-- The script code can be read. -/
theorem Cursor.At.code (h : cur.At p H a vm script m) (fits : cur.Fits script) :
    Bytes p H a m cur.src (script.drop cur.sep) := by
  have size := List.length_drop (i := cur.sep) (l := script)
  have cut := fits.cut
  have room := fits.room
  unfold Cursor.src
  split
  · refine ⟨⟨by have := h.bytes.1.1; omega, fun i hi => by omega⟩, fun i hi => by omega⟩
  refine ⟨by rw [size]; exact h.bytes.1.field _ _ (by omega), fun i hi => ?_⟩
  rw [List.getElem_drop, BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  exact h.bytes.2 _ (by omega)

/-- Writes to a part of the frame are a step that costs nothing. -/
theorem framed_step (held : a.Held p H) (framed : Framed m heap (a.sp + word off) n)
    (fits : off + n ≤ a.top) : a.Step H 0 m heap := .stack held fun x away => by
  have eq := framed.byte (a := x) (n := 1) (i := 0) (fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero _]
    exact held.off_high away fits) (by decide)
  rwa [show x + word 0 = x from BitVec.add_zero _] at eq

/-- A callee leaves the words of the frame above its arguments alone. -/
theorem above_read (step : (a.callee k d n).Step H spent m heap) (held : a.Held p H)
    (used : a.Used H m) (deep : k + d ≤ a.depth) (low : n ≤ k + off)
    (high : off + width ≤ a.top) :
    readLE heap (a.sp + word off) width = readLE m (a.sp + word off) width := by
  have eq := read_copied (dst := a.sp + word off) (src := a.sp + word off) (size := width)
    (off := 0) (n := width) (m := m) (heap := heap) (fun i hi => by
      rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
      exact step.above held used deep (by omega) (by omega)) (by omega)
  simpa [word] using eq

/-- A new object belongs to the inputs of the next steps. -/
theorem Fresh.input {x : Word} (fresh : Fresh p H m heap x) (held : a.Held p H)
    (used : a.Used H m) : a.Input p H heap x :=
  ⟨fresh.read, used.free_off held fresh.free, GoHeap.fresh_safe used.whole fresh.free fresh.live⟩

/-- An error value is new since an earlier memory as well. -/
theorem Issue.since {first : Memory} (issue : Issue p H answer tag value m heap)
    (grown : H.Grown spent first m) : Issue p H answer tag value first heap := by
  cases answer with
  | encoding failure => exact Outcome.since (failure := some failure) issue grown
  | malformed => exact issue
  | ready => exact issue

/-- Every step keeps an error value. -/
theorem Issue.after (issue : Issue p H answer tag value m heap) (held : a.Held p H)
    (used : a.Used H m) (step : a.Step H spent heap out) :
    Issue p H answer tag value m out := by
  cases answer with
  | encoding failure =>
    obtain ⟨tag, aligned, span, words⟩ := issue
    have input := span.mono fun _ h => h.input held used
    have at_ (off : Nat) (fits : off + 8 ≤ 24) := step.read (input.field off 8 fits)
    have first := at_ 0 (by decide)
    rw [show value + BitVec.ofNat 64 0 = value from BitVec.add_zero _] at first
    exact ⟨tag, aligned, span.mono fun _ h => ⟨h.read, h.free, step.grown.live _ h.live⟩,
      first.trans words.1, (at_ 8 (by decide)).trans words.2.1,
      (at_ 16 (by decide)).trans words.2.2⟩
  | malformed => exact issue
  | ready => exact issue

/-- The state at the entry. -/
structure Starting (base back : Word) (a : StackArea) (frame : Nat) (thread vm : Word) (q : Args)
    (keyLen sigLen : Nat) (s : State) : Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = base
  /-- The return link. -/
  link : s.regs 1 = back
  /-- The caller's stack pointer. -/
  stack : s.regs 2 = a.sp + word frame
  /-- The arguments. -/
  passed : Passed q thread vm keyLen sigLen s.regs

/-- The fields of a verifier in fourteen registers. -/
structure Fields (vm : Word) (q : Args) (cur : Cursor) (keyLen sigLen size : Nat)
    (method : UInt8) (r : Nat → Word) : Prop where
  /-- The engine. -/
  engine : r 10 = vm
  /-- The whole signature. -/
  sigAt : r 11 = q.sig ∧ r 12 = word sigLen ∧ r 13 = word q.sigCap
  /-- The signature without its hash type. -/
  derAt : r 14 = q.sig ∧ r 15 = word (sigLen - 1) ∧ r 16 = word q.sigCap
  /-- The public key. -/
  keyAt : r 17 = q.key ∧ r 8 = word keyLen ∧ r 9 = word q.keyCap
  /-- The script code. -/
  codeAt : r 18 = cur.src ∧ r 19 = word (size - cur.sep) ∧ r 20 = word (cur.cap - cur.sep)
  /-- The hash type. -/
  method : r 21 = method.toBitVec.zeroExtend 64

/-- The state after the return. -/
structure Collected (p : Permissions) (H : GoHeap) (a : StackArea) (thread vm : Word) (q : Args)
    (cur : Cursor) (keyLen sigLen size : Nat) (method : UInt8) (answer : Parsed) (spent : Nat)
    (m : Memory) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = btcdRV64NewBaseSigVerifierBase + 132
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = a.sp + 176
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = thread
  /-- The fields after success. -/
  fields : answer = .ready → Fields vm q cur keyLen sigLen size method t.regs
  /-- The error value. -/
  issue : Issue p H answer (t.regs 22) (t.regs 23) m t.mem
  /-- Only the stack area changed, and at most the cost was taken from the
  heap. -/
  step : a.Step H spent m t.mem
  /-- The caller's own link is unchanged. -/
  link : readLE t.mem (a.sp + 176) 8 = readLE m (a.sp + 176) 8

/-- The arguments pass through a call that keeps the registers. -/
theorem Passed.through {keyLen sigLen : Nat} {r l : Nat → Word}
    (passed : Passed q thread vm keyLen sigLen r) (args : VerifierArgs r l) :
    Passed q thread vm keyLen sigLen l := by
  obtain ⟨g, vm0, k0, k1, k2, s0, s1, s2⟩ := args
  exact ⟨g.trans passed.goroutine, vm0.trans passed.engine,
    ⟨k0.trans passed.keyAt.1, k1.trans passed.keyAt.2.1, k2.trans passed.keyAt.2.2⟩,
    ⟨s0.trans passed.sigAt.1, s1.trans passed.sigAt.2.1, s2.trans passed.sigAt.2.2⟩⟩

/-- The frame after the parser returned. -/
structure Halfway (p : Permissions) (H : GoHeap) (V : Service) (a : StackArea) (thread vm : Word)
    (flags : Script.Flags) (q : Args) (sig key : List UInt8) (cur : Cursor)
    (script : List UInt8) (args : Nat → Word) (spent : Nat) (m heap : Memory) : Prop where
  /-- The inputs. -/
  inputs : Inputs p H V a thread vm flags q sig key heap
  /-- The current script. -/
  cursor : cur.At p H a vm script heap
  /-- The arguments. -/
  passed : Passed q thread vm key.length sig.length args
  /-- Their copies in the caller's frame. -/
  saved : ParserSaved heap a.sp args
  /-- The saved link. -/
  link : readLE heap a.sp 8 = btcdRV64NewBaseSigVerifierBase + 132
  /-- The caller's own link. -/
  outer : readLE heap (a.sp + 176) 8 = readLE m (a.sp + 176) 8
  /-- Only the stack area changed, and at most the cost was taken from the
  heap. -/
  step : a.Step H spent m heap

/-- Writes to the local record keep the rest of the frame. -/
theorem Halfway.local {args : Nat → Word}
    (half : Halfway p H V a thread vm flags q sig key cur script args spent m heap)
    (place : Place p H a thread vm) (top : 240 ≤ a.top)
    (framed : Framed heap out (a.sp + 64) 112) :
    Halfway p H V a thread vm flags q sig key cur script args spent m out := by
  have step : a.Step H 0 heap out := framed_step (off := 64) place.held framed (by omega)
  have at_ (off : Word) (away : DisjointRead (a.sp + 64) 112 (a.sp + off) 8) :
      readLE out (a.sp + off) 8 = readLE heap (a.sp + off) 8 := framed _ _ away
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := half.saved
  have base := at_ 0 (DisjointRead.atOffsets _ (by decide))
  rw [show a.sp + (0 : Word) = a.sp from BitVec.add_zero _] at base
  exact {
    inputs := half.inputs.after place step
    cursor := half.cursor.after step
    passed := half.passed
    saved := ⟨(at_ _ (DisjointRead.atOffsets _ (by decide))).trans s0,
      (at_ _ (DisjointRead.atOffsets _ (by decide))).trans s1,
      (at_ _ (DisjointRead.atOffsets _ (by decide))).trans s2,
      (at_ _ (DisjointRead.atOffsets _ (by decide))).trans s3,
      (at_ _ (DisjointRead.atOffsets _ (by decide))).trans s4,
      (at_ _ (DisjointRead.atOffsets _ (by decide))).trans s5,
      (at_ _ (DisjointRead.atOffsets _ (by decide))).trans s6⟩
    link := base.trans half.link
    outer := (at_ _ (DisjointRead.atOffsets _ (by decide))).trans half.outer
    step := half.step.trans step }

/-- An error of the parser goes to the caller with an empty record. -/
private theorem Halfway.fail {args : Nat → Word}
    (half : Halfway p H V a thread vm flags q sig key cur script args spent m t.mem)
    (place : Place p H a thread vm) (top : 240 ≤ a.top) (used : a.Used H m)
    (pc : t.pc = btcdRV64ParseBaseSigVerifierBase + 134) (stack : t.regs 2 = a.sp)
    (goroutine : t.regs 27 = thread) (failed : t.regs 11 ≠ 0) (ne : answer ≠ .ready)
    (issue : Issue p H answer (t.regs 11) (t.regs 12) m t.mem) :
    Served p lib (Collected p H a thread vm q cur key.length sig.length script.length method
      answer spent m) t := by
  have mem : (btcdRV64ParseBaseSigVerifierBase, btcdRV64ParseBaseSigVerifier) ∈ texts :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have held := place.held
  have write : Span p.writable a.sp 240 := by
    simpa [word] using held.high (off := 0) (n := 240) held.write (by omega)
  have read : Span p.readable a.sp 240 := by
    simpa [word] using held.high (off := 0) (n := 240) held.read (by omega)
  have safe := Deletion.codeApart write (place.code _ mem).2
  have one := selectFailed (r := t.regs) (half.inputs.loaded _ mem).2 (place.code _ mem) failed
  rw [← pc] at one
  refine Served.block one fun u ⟨upc, uregs, umem⟩ => ?_
  rw [← umem] at half
  have two := clearRecord (r := u.regs) (half.inputs.loaded _ mem).2 (place.code _ mem) safe
    write place.aligned.1 (by rw [uregs]; exact stack) false
  rw [← show u.pc = btcdRV64ParseBaseSigVerifierBase + (if false = true then 220 else 356) from
    upc] at two
  refine Served.block two fun v ⟨vpc, vmem, vregs⟩ => ?_
  have clear : Framed u.mem v.mem (a.sp + 64) 112 := by
    rw [vmem]
    exact parserClear_framed _ _ 14 (Nat.le_refl _)
  have last := half.local place top clear
  have reg (j : Nat) (hj : j ≠ 5) : v.regs j = t.regs j := (vregs j hj).trans (congrFun uregs j)
  have ret := derRecord (r := v.regs) (last.inputs.loaded _ mem).2 (place.code _ mem) read
    place.aligned.1 last.link ((reg 2 (by decide)).trans stack)
    (by rw [vmem]; exact fun i hi => clearRecord_word _ _ i hi)
  rw [← show v.pc = btcdRV64ParseBaseSigVerifierBase + 416 from vpc] at ret
  obtain ⟨_, w, path, _, jump, wpc, wsp, wg, wmem, _, w22, w23⟩ := ret
  refine .code (path.tail jump) (.done ?_)
  exact {
    pc := wpc
    stack := wsp
    thread := wg.trans ((reg 27 (by decide)).trans goroutine)
    fields := fun eq => absurd eq ne
    issue := by
      rw [w22, w23, wmem, reg 11 (by decide), reg 12 (by decide)]
      rw [← umem] at issue
      exact issue.after held used (framed_step (off := 64) held clear (by omega))
    step := by rw [wmem]; exact last.step
    link := by rw [wmem]; exact last.outer }

/-- After a nil error, the caller gets all fields of the verifier. -/
private theorem Halfway.fill {args : Nat → Word}
    (half : Halfway p H V a thread vm flags q sig key cur script args spent m t.mem)
    (place : Place p H a thread vm) (top : 240 ≤ a.top) (fits : cur.Fits script)
    (sizes : Sizes q sig key method)
    (pc : t.pc = btcdRV64ParseBaseSigVerifierBase + 134) (stack : t.regs 2 = a.sp)
    (goroutine : t.regs 27 = thread) (nil : t.regs 11 = 0)
    (hashType : t.regs 10 = method.toBitVec.zeroExtend 64) :
    Served p lib (Collected p H a thread vm q cur key.length sig.length script.length method
      .ready spent m) t := by
  have mem : (btcdRV64ParseBaseSigVerifierBase, btcdRV64ParseBaseSigVerifier) ∈ texts :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have held := place.held
  have write : Span p.writable a.sp 240 := by
    simpa [word] using held.high (off := 0) (n := 240) held.write (by omega)
  have read : Span p.readable a.sp 240 := by
    simpa [word] using held.high (off := 0) (n := 240) held.read (by omega)
  have safe := Deletion.codeApart write (place.code _ mem).2
  obtain ⟨_, _, _, _, len, cap, engine⟩ := half.saved
  have pos := sizes.pos
  have limit := sizes.limit.1
  have caps := sizes.caps.1
  have inside := fits.inside
  have room := fits.room
  have cut := fits.cut
  have num {n : Nat} (small : n < 2 ^ 63) : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat]
    omega
  obtain ⟨g, vm0, keyAt, sigPtr, sigLen, sigCap⟩ := half.passed
  have cursor := half.cursor
  have one := selectSlice (r := t.regs) (half.inputs.loaded _ mem).2 (place.code _ mem) stack
    read place.aligned.1 nil (engine.trans vm0) (len.trans sigLen) (cap.trans sigCap)
    (by rw [word_pred pos, num (by omega), num caps.2]; omega)
    (cursor.fields.mono fun _ h => h.read) place.aligned.2.2 cursor.scripts.1 cursor.scripts.2
    cursor.place.1 cursor.place.2
    (by rw [num (by omega), num inside.2]; exact inside.1)
    (cursor.span.mono fun _ h => h.read) fits.aligned cursor.slice.1
    ((congrArg (readLE t.mem · 8) (BitVec.add_assoc _ _ _).symm).trans cursor.slice.2.1)
    ((congrArg (readLE t.mem · 8) (BitVec.add_assoc _ _ _).symm).trans cursor.slice.2.2)
    (by rw [num (by omega), num (by omega)]; exact cut)
  rw [← pc] at one
  refine Served.block one fun u ⟨umem, upc, usp, ug, u5, u6, u7, u24, u12, u25, u8, u10⟩ => ?_
  rw [← umem] at half
  have two := clearRecord (r := u.regs) (half.inputs.loaded _ mem).2 (place.code _ mem) safe
    write place.aligned.1 usp true
  rw [← show u.pc = btcdRV64ParseBaseSigVerifierBase + (if true = true then 220 else 356) from
    upc] at two
  refine Served.block two fun v ⟨vpc, vmem, vregs⟩ => ?_
  have clear : Framed u.mem v.mem (a.sp + 64) 112 := by
    rw [vmem]
    exact parserClear_framed _ _ 14 (Nat.le_refl _)
  have half := half.local place top clear
  have reg (j : Nat) (hj : j ≠ 26) : v.regs j = u.regs j := vregs j hj
  have three := recordFillWith (r := v.regs) (half.inputs.loaded _ mem).2 (place.code _ mem) safe
    write place.aligned.1 read ((reg 2 (by decide)).trans usp) half.saved
    ((reg 5 (by decide)).trans (u5.trans vm0.symm)) ((reg 6 (by decide)).trans u6)
    ((reg 7 (by decide)).trans u7) ((reg 24 (by decide)).trans u24)
    ((reg 12 (by decide)).trans (u12.trans sigLen.symm))
    ((reg 25 (by decide)).trans (by rw [u25, sigLen]))
    ((reg 8 (by decide)).trans (u8.trans sigCap.symm))
  rw [← show v.pc = btcdRV64ParseBaseSigVerifierBase + 280 from vpc] at three
  refine Served.block three fun w ⟨wpc, wmem, wsp, wg, w10, w11, w12, w8⟩ => ?_
  have filled : Framed v.mem w.mem (a.sp + 64) 112 := by
    rw [wmem]
    exact recordFields_framed _ _ _ _ _ _ _
  have half := half.local place top filled
  have ret := recordReturnWith (r := w.regs) (heap := v.mem) (half.inputs.loaded _ mem).2
    (place.code _ mem) read place.aligned.1 half.link wsp w11 w12 w8 (by rw [w10]; exact wmem)
  rw [← wpc] at ret
  obtain ⟨_, x, path, _, jump, xpc, xsp, xg, xmem, regs, x22, x23⟩ := ret
  refine .code (path.tail jump) (.done ?_)
  obtain ⟨r10, r11, r12, r13, r14, r15, r16, r17, r8, r9, r18, r19, r20, r21⟩ := regs
  have minus {x : Nat} (le : cur.sep ≤ x) : word x - word cur.sep = word (x - cur.sep) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_sub_cancel_left, Nat.add_comm, word, word, word, BitVec.ofNat_add,
      BitVec.add_sub_cancel]
  exact {
    pc := xpc
    stack := xsp
    thread := xg.trans (wg.trans ((reg 27 (by decide)).trans (ug.trans goroutine)))
    fields := fun _ => {
      engine := r10.trans vm0
      sigAt := ⟨r11.trans sigPtr, r12.trans sigLen, r13.trans sigCap⟩
      derAt := ⟨r14.trans sigPtr, by rw [r15, sigLen, word_pred pos], r16.trans sigCap⟩
      keyAt := ⟨r17.trans keyAt.1, r8.trans keyAt.2.1, r9.trans keyAt.2.2⟩
      codeAt := by
        refine ⟨?_, r19.trans (minus cut), r20.trans (minus (cut.trans room.1))⟩
        rw [r18, slice_start (by rw [num (by omega), num room.2]; omega)
          (by rw [num room.2]; exact room.2)]
        unfold Cursor.src
        by_cases eq : cur.sep = cur.cap
        · rw [eq, ite_eq_left rfl, ite_eq_left rfl]
        rw [ite_eq_right eq, ite_eq_right fun h => eq (by
          have := congrArg BitVec.toNat h
          rwa [num (by omega), num room.2] at this)]
      method := r21.trans (w10.trans ((reg 10 (by decide)).trans (u10.trans hashType))) }
    issue := ⟨x22, x23⟩
    step := by rw [xmem]; exact half.step
    link := by rw [xmem]; exact half.outer }

/-- From the entry to the call of the signature parser. -/
private theorem Starting.parser
    (start : Starting btcdRV64ParseBaseSigVerifierBase (btcdRV64NewBaseSigVerifierBase + 132) a 176
      thread vm q key.length sig.length s)
    (inputs : Inputs p H V a thread vm flags q sig key s.mem) (place : Place p H a thread vm)
    (cursor : cur.At p H a vm script s.mem) (deep : 80 ≤ a.depth) (top : 240 ≤ a.top) :
    CheckedArrives p s (fun t =>
      Entered (a.callee 80 (a.depth - 80) 144) thread vm q key.length sig.length t ∧
      Halfway p H V a thread vm flags q sig key cur script t.regs 0 s.mem t.mem) := by
  have mem : (btcdRV64ParseBaseSigVerifierBase, btcdRV64ParseBaseSigVerifier) ∈ texts :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have held := place.held
  have bound := inputs.bound
  have write : Span p.writable a.sp 240 := by
    simpa [word] using held.high (off := 0) (n := 240) held.write (by omega)
  have high := write.1
  have plain (m : Memory) : readLE m (a.sp + 0) 8 = readLE m a.sp 8 :=
    congrArg (readLE m · 8) (BitVec.add_zero _)
  have run := callValueParser (r := s.regs) (inputs.loaded _ mem).2 (place.code _ mem)
    (Deletion.codeApart write (place.code _ mem).2) write place.aligned.1 start.stack
    (by
      rw [start.passed.goroutine]
      exact ⟨place.aligned.2.1, inputs.guard.mono fun _ h => h.read⟩)
    (by
      rw [start.passed.goroutine, BitVec.toNat_add]
      simp only [BitVec.reduceToNat]
      omega)
  rw [← start.pc] at run
  obtain ⟨t, path, pc, link, sp, args, framed, saved, back, outer⟩ := run
  have step : a.Step H 0 s.mem t.mem := framed_step (off := 0) (n := 240) held (by
    rw [show a.sp + word 0 = a.sp from BitVec.add_zero _]
    exact framed) (by omega)
  have passed := start.passed.through args
  exact ⟨t, path, {
    pc := pc
    link := link.trans (by rw [start.pc])
    stack := sp.trans (BitVec.sub_add_cancel _ _).symm
    passed := passed }, {
    inputs := inputs.after place step
    cursor := cursor.after step
    passed := passed
    saved := saved
    link := (plain _).symm.trans (back.trans start.link)
    outer := outer
    step := step }⟩

/-- A step of the parser keeps the frame of its caller. -/
private theorem Halfway.after {args : Nat → Word}
    (half : Halfway p H V a thread vm flags q sig key cur script args spent m heap)
    (place : Place p H a thread vm) (deep : 80 ≤ a.depth) (top : 240 ≤ a.top)
    (step : (a.callee 80 (a.depth - 80) 144).Step H more heap out)
    (link : readLE out ((a.callee 80 (a.depth - 80) 144).sp + 80) 8 =
      readLE heap ((a.callee 80 (a.depth - 80) 144).sp + 80) 8) :
    Halfway p H V a thread vm flags q sig key cur script args (spent + more) m out := by
  have held := place.held
  have own := step.caller held (by omega) (by omega)
  have at_ (off : Nat) (low : 64 ≤ off) (high : off + 8 ≤ 240) :
      readLE out (a.sp + word off) 8 = readLE heap (a.sp + word off) 8 :=
    above_read step held half.inputs.used (by omega) (by omega) (by omega)
  have base : (a.callee 80 (a.depth - 80) 144).sp + 80 = a.sp := BitVec.sub_add_cancel _ _
  rw [base] at link
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := half.saved
  exact {
    inputs := half.inputs.after place own
    cursor := half.cursor.after own
    passed := half.passed
    saved := ⟨(at_ 184 (by decide) (by decide)).trans s0,
      (at_ 192 (by decide) (by decide)).trans s1, (at_ 200 (by decide) (by decide)).trans s2,
      (at_ 208 (by decide) (by decide)).trans s3, (at_ 216 (by decide) (by decide)).trans s4,
      (at_ 224 (by decide) (by decide)).trans s5, (at_ 232 (by decide) (by decide)).trans s6⟩
    link := link.trans half.link
    outer := (at_ 176 (by decide) (by decide)).trans half.outer
    step := half.step.trans own }

/-- Every run returns the fields of the verifier or the error of the
parser. -/
theorem collect_run
    (start : Starting btcdRV64ParseBaseSigVerifierBase (btcdRV64NewBaseSigVerifierBase + 132) a 176
      thread vm q key.length sig.length s)
    (inputs : Inputs p H V a thread vm flags q sig key s.mem) (place : Place p H a thread vm)
    (cursor : cur.At p H a vm script s.mem) (fits : cur.Fits script)
    (deep : 128 ≤ a.depth ∧ 80 + V.depth ≤ a.depth) (top : 240 ≤ a.top)
    (sizes : Sizes q sig key method) (room : parseCost H V ≤ H.room s.mem)
    (boxes : Boxes p lib H) (parses : Ecdsa.Parses p lib H V) :
    Served p lib (Collected p H a thread vm q cur key.length sig.length script.length method
      (parsed flags sig key) (parseCost H V) s.mem) s := by
  have held := place.held
  have used := inputs.used
  refine Served.block (start.parser inputs place cursor (by omega) top)
    fun t ⟨entered, first⟩ => ?_
  have inner := first.inputs.callee (k := 80) (d := a.depth - 80) (n := 144) held (by omega)
    (by omega)
  refine (parser_run entered inner (place.callee (by omega) (by omega) (by decide))
    ⟨by change 48 ≤ a.depth - 80; omega, by change V.depth ≤ a.depth - 80; omega, Nat.le_refl _⟩
    sizes (by have := first.step.grown.room; omega) boxes parses).bind fun u done => ?_
  have second := first.after place (by omega) top done.step done.link
  rw [Nat.zero_add] at second
  have issue := done.issue.since first.step.grown
  have stack : u.regs 2 = a.sp := done.stack.trans (BitVec.sub_add_cancel _ _)
  have method := done.method
  cases out : parsed flags sig key with
  | encoding failure =>
    rw [out] at issue
    exact second.fail place top used done.pc stack done.thread
      (by rw [issue.1]; decide) (by simp) issue
  | malformed =>
    rw [out] at issue
    exact second.fail place top used done.pc stack done.thread
      (by rw [issue.1]; decide) (by simp) issue
  | ready =>
    rw [out] at issue
    exact second.fill place top fits sizes done.pc stack done.thread issue.1 (method out)

end BtcLean.Impl.ISA.RV64.SigParse
