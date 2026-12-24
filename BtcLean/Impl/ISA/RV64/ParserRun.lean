import BtcLean.Impl.ISA.RV64.EncodingRun
import BtcLean.Impl.ISA.RV64.ExecuteEncodingFrame
import BtcLean.Impl.ISA.RV64.ExecuteDerParser
import BtcLean.Impl.ISA.RV64.ExecuteParseBranch
import BtcLean.Impl.ISA.RV64.ExecuteParseResult
import BtcLean.Impl.ISA.RV64.ParseCall

/-!
  # The RV64 signature parser for any signature and key

  ParseBaseSigAndPubkey takes the hash type off the signature, runs the two
  encoding checks and asks the secp256k1 package whether the key and the
  signature parse. The signature is not empty, because btcd answers an empty
  one before it gets here.

  Checked claims:
  * Every run returns the hash type, the script error of the encoding check, or
    the error that reports a failed parse.
  * Only the stack area and free heap memory change.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (DerFailure keyParses signatureParses)

set_option maxRecDepth 32768

/-- The two slices that the parser and its callers pass on. -/
structure Args where
  /-- The first byte of the public key. -/
  key : Word
  /-- The capacity of the key slice. -/
  keyCap : Nat
  /-- The first byte of the signature. -/
  sig : Word
  /-- The capacity of the signature slice. -/
  sigCap : Nat

/-- The seven argument registers and the goroutine. -/
structure Passed (q : Args) (thread vm : Word) (keyLen sigLen : Nat) (r : Nat → Word) :
    Prop where
  /-- The goroutine. -/
  goroutine : r 27 = thread
  /-- The engine. -/
  engine : r 16 = vm
  /-- The public key. -/
  keyAt : r 10 = q.key ∧ r 11 = word keyLen ∧ r 12 = word q.keyCap
  /-- The signature. -/
  sigAt : r 13 = q.sig ∧ r 14 = word sigLen ∧ r 15 = word q.sigCap

/-- The facts about the signature and the key that do not depend on the
memory. -/
structure Sizes (q : Args) (sig key : List UInt8) (method : UInt8) : Prop where
  /-- The last byte is the hash type. -/
  last : sig.getLast? = some method
  /-- Both come from the script stack. -/
  limit : sig.length ≤ 520 ∧ key.length ≤ 520
  /-- The slices fit their capacities, which are valid Go slice capacities. -/
  caps : (sig.length ≤ q.sigCap ∧ q.sigCap < 2 ^ 63) ∧ key.length ≤ q.keyCap ∧ q.keyCap < 2 ^ 63

/-- Everything that the parser and its callers read. -/
structure Inputs (p : Permissions) (H : GoHeap) (V : Service) (a : StackArea) (thread vm : Word)
    (flags : Script.Flags) (q : Args) (sig key : List UInt8) (m : Memory) : Prop
    extends World p H a thread vm flags m where
  /-- The code and the constants of the secp256k1 package. -/
  image : ∀ x, V.image x → a.Input p H m x ∧ m x = V.bytes x
  /-- The public key. -/
  keyAt : Bytes p H a m q.key key
  /-- The signature. -/
  sigAt : Bytes p H a m q.sig sig

/-- What the parser makes of a signature and a key. -/
inductive Parsed where
  /-- The signature breaks a DER rule, and the script fails. -/
  | encoding (failure : DerFailure)
  /-- The key or the signature does not parse, and the check is false. -/
  | malformed
  /-- Both parse, and the check goes on. -/
  | ready

/-- The result of the parser. -/
def parsed (flags : Script.Flags) (sig key : List UInt8) : Parsed :=
  match fault flags sig with
  | some failure => .encoding failure
  | none => if keyParses key && signatureParses sig.dropLast then .ready else .malformed

/-- The Go error value for a result. -/
def Issue (p : Permissions) (H : GoHeap) (out : Parsed) (tag value : Word) (m heap : Memory) :
    Prop :=
  match out with
  | .encoding failure => Outcome p H (some failure) tag value m heap
  | .malformed => tag = btcdRV64ErrorStringITabBase ∧ value = btcdRV64ECDSAParseErrorBase
  | .ready => tag = 0 ∧ value = 0

/-- The state after the return of the parser. -/
structure Returned (p : Permissions) (H : GoHeap) (a : StackArea) (thread : Word) (out : Parsed)
    (method : UInt8) (spent : Nat) (m : Memory) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = btcdRV64ParseBaseSigVerifierBase + 134
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = a.sp + 80
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = thread
  /-- The hash type after success. -/
  method : out = .ready → t.regs 10 = method.toBitVec.zeroExtend 64
  /-- The error value. -/
  issue : Issue p H out (t.regs 11) (t.regs 12) m t.mem
  /-- Only the stack area changed, and at most the cost was taken from the
  heap. -/
  step : a.Step H spent m t.mem
  /-- The caller's own link is unchanged. -/
  link : readLE t.mem (a.sp + 80) 8 = readLE m (a.sp + 80) 8

/-- The state at the entry of the parser. -/
structure Entered (a : StackArea) (thread vm : Word) (q : Args) (keyLen sigLen : Nat)
    (s : State) : Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = btcdRV64ParseBaseSigAndPubkeyBase
  /-- The return link. -/
  link : s.regs 1 = btcdRV64ParseBaseSigVerifierBase + 134
  /-- The caller's stack pointer. -/
  stack : s.regs 2 = a.sp + 80
  /-- The arguments. -/
  passed : Passed q thread vm keyLen sigLen s.regs

/-- The frame of the parser during its calls. -/
structure Slots (a : StackArea) (vm : Word) (q : Args) (keyLen sigLen : Nat) (method : UInt8)
    (up : Word) (m : Memory) : Prop where
  /-- The saved link. -/
  link : readLE m (a.sp + 0) 8 = btcdRV64ParseBaseSigVerifierBase + 134
  /-- The caller's own link. -/
  outer : readLE m (a.sp + 80) 8 = up
  /-- The hash type. -/
  method : (readLE m (a.sp + 44) 4).truncate 32 = method.toBitVec.zeroExtend 32
  /-- The public key. -/
  keyAt : readLE m (a.sp + 88) 8 = q.key ∧ readLE m (a.sp + 96) 8 = word keyLen ∧
    readLE m (a.sp + 104) 8 = word q.keyCap
  /-- The signature without its hash type. -/
  derAt : readLE m (a.sp + 112) 8 = q.sig ∧ readLE m (a.sp + 48) 8 = word (sigLen - 1) ∧
    readLE m (a.sp + 128) 8 = word q.sigCap
  /-- The engine. -/
  engine : readLE m (a.sp + 136) 8 = vm

variable {p : Permissions} {lib : Library} {H : GoHeap} {V : Service} {a : StackArea}
  {thread vm up : Word} {flags : Script.Flags} {q : Args} {sig key : List UInt8} {method : UInt8}
  {m heap : Memory} {spent more k d n keyLen sigLen : Nat} {s t : State}

/-- The signature is not empty. -/
theorem Sizes.pos (sizes : Sizes q sig key method) : 0 < sig.length :=
  List.length_pos_of_ne_nil fun nil => by
    have last := sizes.last
    rw [nil] at last
    contradiction

/-- The inputs pass to a callee. -/
theorem Inputs.callee (inputs : Inputs p H V a thread vm flags q sig key m) (held : a.Held p H)
    (deep : k + d ≤ a.depth) (fits : n ≤ k + a.top) :
    Inputs p H V (a.callee k d n) thread vm flags q sig key m where
  toWorld := inputs.toWorld.callee held deep fits
  image x mem := ⟨(inputs.image x mem).1.callee held deep fits, (inputs.image x mem).2⟩
  keyAt := inputs.keyAt.callee held deep fits
  sigAt := inputs.sigAt.callee held deep fits

/-- Every step keeps the inputs. -/
theorem Inputs.after (inputs : Inputs p H V a thread vm flags q sig key m)
    (place : Place p H a thread vm) (step : a.Step H spent m heap) :
    Inputs p H V a thread vm flags q sig key heap where
  toWorld := inputs.toWorld.after place step
  image x mem := ⟨(inputs.image x mem).1.after step,
    (step.byte (inputs.image x mem).1).trans (inputs.image x mem).2⟩
  keyAt := inputs.keyAt.after step
  sigAt := inputs.sigAt.after step

/-- A callee leaves the frame above its argument slots alone, and the saved
link below them. -/
def Keeps (a : StackArea) (m heap : Memory) : Prop :=
  ∀ i < 144, i < 8 ∨ 32 ≤ i → heap (a.sp + word i) = m (a.sp + word i)

/-- Reads of the kept part of the frame. -/
theorem Keeps.read (keeps : Keeps a m heap) {off width : Nat}
    (part : off + width ≤ 8 ∨ 32 ≤ off) (fits : off + width ≤ 144) :
    readLE heap (a.sp + word off) width = readLE m (a.sp + word off) width := by
  have eq := read_copied (dst := a.sp + word off) (src := a.sp + word off) (size := width)
    (off := 0) (n := width) (m := m) (heap := heap) (fun i hi => by
      rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
      exact keeps _ (by omega) (by omega)) (by omega)
  simpa [word] using eq

/-- The frame survives a call. -/
theorem Slots.after (slots : Slots a vm q keyLen sigLen method up m) (keeps : Keeps a m heap) :
    Slots a vm q keyLen sigLen method up heap where
  link := (keeps.read (off := 0) (by decide) (by decide)).trans slots.link
  outer := (keeps.read (off := 80) (by decide) (by decide)).trans slots.outer
  method := by
    rw [show readLE heap (a.sp + 44) 4 = _ from
      keeps.read (off := 44) (width := 4) (by decide) (by decide)]
    exact slots.method
  keyAt := ⟨(keeps.read (off := 88) (by decide) (by decide)).trans slots.keyAt.1,
    (keeps.read (off := 96) (by decide) (by decide)).trans slots.keyAt.2.1,
    (keeps.read (off := 104) (by decide) (by decide)).trans slots.keyAt.2.2⟩
  derAt := ⟨(keeps.read (off := 112) (by decide) (by decide)).trans slots.derAt.1,
    (keeps.read (off := 48) (by decide) (by decide)).trans slots.derAt.2.1,
    (keeps.read (off := 128) (by decide) (by decide)).trans slots.derAt.2.2⟩
  engine := (keeps.read (off := 136) (by decide) (by decide)).trans slots.engine

/-- The state between two calls of the parser. -/
structure Paused (p : Permissions) (H : GoHeap) (V : Service) (a : StackArea) (thread vm : Word)
    (flags : Script.Flags) (q : Args) (sig key : List UInt8) (method : UInt8) (spent : Nat)
    (m heap : Memory) : Prop where
  /-- The inputs. -/
  inputs : Inputs p H V a thread vm flags q sig key heap
  /-- The frame. -/
  slots : Slots a vm q key.length sig.length method (readLE m (a.sp + 80) 8) heap
  /-- Only the stack area changed, and at most the cost was taken from the
  heap. -/
  step : a.Step H spent m heap

/-- A call keeps the frame and the inputs. -/
theorem Paused.after {out : Memory}
    (paused : Paused p H V a thread vm flags q sig key method spent m heap)
    (place : Place p H a thread vm) (step : a.Step H more heap out) (keeps : Keeps a heap out) :
    Paused p H V a thread vm flags q sig key method (spent + more) m out :=
  ⟨paused.inputs.after place step, paused.slots.after keeps, paused.step.trans step⟩

/-- The stack area covers the frame and the callees of the parser. -/
structure Deep (V : Service) (a : StackArea) : Prop where
  /-- The encoding checks. -/
  check : 48 ≤ a.depth
  /-- The parse calls. -/
  parse : V.depth ≤ a.depth
  /-- The frame, the caller's link and the argument slots. -/
  top : 144 ≤ a.top

/-- A returned encoding check left the frame of the parser alone. -/
theorem Checked.keeps {back : Word} {failure : Option DerFailure}
    (done : Checked p H (a.callee 48 0 72) thread back failure more heap t) (held : a.Held p H)
    (used : a.Used H heap) (deep : Deep V a) :
    a.Step H more heap t.mem ∧ Keeps a heap t.mem ∧ t.regs 2 = a.sp := by
  have check := deep.check
  have top := deep.top
  refine ⟨done.step.caller held (by omega) (by omega), fun i hi part => ?_,
    done.stack.trans (BitVec.sub_add_cancel _ _)⟩
  rcases part with low | high
  · have eq := done.link i low
    change t.mem (a.sp - word 48 + word (48 + i)) = heap (a.sp - word 48 + word (48 + i)) at eq
    rwa [show a.sp - word 48 + word (48 + i) = a.sp + word i by
      rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc, ← word, ← word,
        BitVec.sub_add_cancel]] at eq
  exact done.step.above held used (by omega) (by omega) (by omega)

/-- A returned parse call left the frame of the parser alone. -/
theorem parse_keeps {back : Word} {answer : Bool}
    (done : Ecdsa.ParseReply H V ⟨a.sp, thread, back⟩ answer heap t) (held : a.Held p H)
    (used : a.Used H heap) (deep : Deep V a) :
    a.Step H V.fee heap t.mem ∧ Keeps a heap t.mem := by
  have top := deep.top
  have high := (held.base held.write).1
  refine ⟨⟨done.grown, fun x safe off => done.kept x safe ?_⟩, fun i hi part =>
    done.kept _ (used.area.2 i (by omega)) ?_⟩
  · exact held.off_high (off := 8) (n := 24) off (by omega)
  change 24 ≤ (a.sp + word i - (a.sp + 8)).toNat
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, word, BitVec.toNat_ofNat]
  simp only [BitVec.reduceToNat]
  omega

/-- One less than a positive length. -/
theorem word_pred (pos : 0 < n) : word n + -1 = word (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [word, word, Nat.succ_eq_add_one, BitVec.ofNat_add, BitVec.add_assoc]
  exact BitVec.add_zero _

/-- From the entry to the call of the signature encoding check. -/
theorem Entered.split (entered : Entered a thread vm q key.length sig.length s)
    (inputs : Inputs p H V a thread vm flags q sig key s.mem) (place : Place p H a thread vm)
    (deep : Deep V a) (sizes : Sizes q sig key method) :
    CheckedArrives p s (fun t =>
      Asked btcdRV64CheckSignatureEncodingBase (a.callee 48 0 72) thread vm
        (btcdRV64ParseBaseSigAndPubkeyBase + 222) q.sig (sig.length - 1) t ∧
      Paused p H V a thread vm flags q sig key method 0 s.mem t.mem) := by
  have mem : (btcdRV64ParseBaseSigAndPubkeyBase, btcdRV64ParseBaseSigAndPubkey) ∈ texts :=
    .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have held := place.held
  have top := deep.top
  have check := deep.check
  have bound := inputs.bound
  have write : Span p.writable a.sp 144 := by
    simpa [word] using held.high (off := 0) (n := 144) held.write (by omega)
  have high := write.1
  have pos := sizes.pos
  have small := sizes.limit.1
  obtain ⟨g, engine, keyAt, sigPtr, sigLen, sigCap⟩ := entered.passed
  have len := word_pred pos
  have spot : s.regs 13 + (s.regs 14 + -1) = q.sig + word (sig.length - 1) := by
    rw [sigPtr, sigLen, len]
  have lastByte := inputs.sigAt.1.field (sig.length - 1) 1 (by omega)
  have guard : DataAccess p.readable (s.regs 27 + 16) 8 := by
    rw [g]
    exact ⟨place.aligned.2.1, inputs.guard.mono fun _ h => h.read⟩
  obtain ⟨t, call⟩ := callEncodingWith (sp := a.sp) (method := method) (bits := flagWord flags)
    (inputs.loaded _ mem).2 (place.code _ mem)
    (Deletion.codeApart write (place.code _ mem).2) write place.aligned.1 entered.stack guard
    (by
      rw [g, BitVec.toNat_add]
      simp only [BitVec.reduceToNat]
      omega) entered.pc
    (by
      rw [sigLen, len]
      simp only [word, BitVec.toNat_ofNat]
      omega)
    (by
      rw [spot]
      exact ⟨Nat.mod_one _, lastByte.mono fun _ h => h.read⟩)
    (by
      rw [spot, readByte, inputs.sigAt.2 _ (by omega)]
      have last := sizes.last
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj] at last
      rw [last])
    (by
      rw [spot]
      simpa [word] using held.apart (off := 0) (n := 144) (lastByte.mono fun _ h => h.away)
        (by omega))
    (by
      rw [engine]
      exact ⟨by have := place.aligned.2.2; omega, inputs.flags.1.mono fun _ h => h.read⟩)
    (by rw [engine]; exact inputs.flags.2) (flagWord_bits flags).2.2.1
    (by
      rw [engine]
      simpa [word] using held.apart (off := 0) (n := 144) (inputs.flags.1.mono fun _ h => h.away)
        (by omega))
  have step : a.Step H 0 s.mem t.mem := .stack held fun x off => by
    have eq := call.frame.byte (a := x) (n := 1) (i := 0) (fun i hi => by
      obtain rfl : i = 0 := by omega
      rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero _]
      exact held.off_base off top) (by decide)
    rwa [show x + word 0 = x from BitVec.add_zero _] at eq
  obtain ⟨link, outer, key0, key1, key2, sig0, sig1, sig2, vm0⟩ := call.saved
  refine ⟨t, call.trace, ?_, inputs.after place step, ?_, step⟩
  · exact {
      pc := call.pc
      link := call.link
      even := by decide
      stack := call.stack.trans (BitVec.sub_add_cancel _ _).symm
      goroutine := call.thread.trans g
      engine := call.engine.trans engine
      slice := ⟨call.slice.1.trans sigPtr, call.slice.2.1.trans (by rw [sigLen, len])⟩ }
  exact {
    link := link.trans entered.link
    outer := outer
    method := call.methodWord
    keyAt := ⟨key0.trans keyAt.1, key1.trans keyAt.2.1, key2.trans keyAt.2.2⟩
    derAt := ⟨sig0.trans sigPtr, sig1.trans (by rw [sigLen, len]), sig2.trans sigCap⟩
    engine := vm0.trans engine }

/-- A step with room to spare. -/
theorem step_le (step : a.Step H spent m heap) (le : spent ≤ more) : a.Step H more m heap :=
  ⟨⟨step.grown.live, step.grown.room.trans (Nat.add_le_add_left le _)⟩, step.kept⟩

/-- An error value that is new since a later memory is new since an earlier
one. -/
theorem Outcome.since {first : Memory} {failure : Option DerFailure} {tag value : Word}
    (out : Outcome p H failure tag value m heap) (grown : H.Grown spent first m) :
    Outcome p H failure tag value first heap := by
  cases failure with
  | none => exact out
  | some _ => exact ⟨out.1, out.2.1, out.2.2.1.mono fun _ h =>
      ⟨h.read, fun used => h.free (grown.live _ used), h.live⟩, out.2.2.2⟩

/-- The bytes without the last one. -/
theorem Bytes.dropLast {ptr : Word} {bytes : List UInt8} (h : Bytes p H a m ptr bytes) :
    Bytes p H a m ptr bytes.dropLast := by
  have short := List.length_dropLast (xs := bytes)
  refine ⟨⟨by have := h.1.1; omega, fun i hi => h.1.2 i (by omega)⟩, fun i hi => ?_⟩
  rw [List.getElem_dropLast]
  exact h.2 i (by omega)

/-- From the return of the signature check to the call of the key check. -/
theorem Paused.next (paused : Paused p H V a thread vm flags q sig key method spent m t.mem)
    (place : Place p H a thread vm) (deep : Deep V a)
    (pc : t.pc = btcdRV64ParseBaseSigAndPubkeyBase + 222) (stack : t.regs 2 = a.sp)
    (goroutine : t.regs 27 = thread) (nil : t.regs 10 = 0) :
    CheckedArrives p t (fun u =>
      Asked btcdRV64CheckPubKeyEncodingBase (a.callee 48 0 72) thread vm
        (btcdRV64ParseBaseSigAndPubkeyBase + 238) q.key key.length u ∧
      Paused p H V a thread vm flags q sig key method spent m u.mem) := by
  have mem : (btcdRV64ParseBaseSigAndPubkeyBase, btcdRV64ParseBaseSigAndPubkey) ∈ texts :=
    .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have top := deep.top
  have read : Span p.readable a.sp 144 := by
    simpa [word] using place.held.high (off := 0) (n := 144) place.held.read (by omega)
  have slots := paused.slots
  obtain ⟨u, path, upc, usp, ug, ulink, umem, u10, u11, u12, _⟩ := policyNext (r := t.regs)
    (paused.inputs.loaded _ mem).2 (place.code _ mem) stack nil slots.engine slots.keyAt.1
    slots.keyAt.2.1 slots.keyAt.2.2 read place.aligned.1
  rw [← pc] at path
  exact ⟨u, path, {
    pc := upc
    link := ulink
    even := by decide
    stack := usp.trans (BitVec.sub_add_cancel _ _).symm
    goroutine := ug.trans goroutine
    engine := u10
    slice := ⟨u11, u12⟩ }, umem ▸ paused⟩

/-- The entry condition of a parse call of the parser. -/
theorem Paused.entry {f : Word × Array (BitVec 8)} {back ptr : Word} {cap : Nat}
    {bytes : List UInt8}
    (paused : Paused p H V a thread vm flags q sig key method spent m t.mem)
    (place : Place p H a thread vm) (deep : Deep V a) (mem : f ∈ texts) (pc : t.pc = f.1)
    (link : t.regs 1 = back) (even : back &&& ~~~1 = back) (stack : t.regs 2 = a.sp)
    (goroutine : t.regs 27 = thread) (bytesAt : Bytes p H a t.mem ptr bytes)
    (limit : bytes.length ≤ 520) (fits : bytes.length ≤ cap ∧ cap < 2 ^ 63)
    (regs : t.regs 10 = ptr ∧ t.regs 11 = word bytes.length ∧ t.regs 12 = word cap)
    (room : V.fee ≤ H.room t.mem) :
    Ecdsa.ParseEntry p H V ⟨a.sp, thread, back⟩ f bytes t := by
  have held := place.held
  have top := deep.top
  have parse := deep.parse
  have area : a.callee 0 V.depth 32 = (⟨a.sp, thread, back⟩ : Ecdsa.Call).parseArea V := by
    rw [StackArea.callee, show a.sp - word 0 = a.sp from BitVec.sub_zero _]
    rfl
  have inner := paused.inputs.callee (k := 0) (d := V.depth) (n := 32) held (by omega) (by omega)
  have owned := held.callee (k := 0) (d := V.depth) (n := 32) (by omega) (by omega)
  have own := bytesAt.callee (k := 0) (d := V.depth) (n := 32) held (by omega) (by omega)
  have bound := paused.inputs.bound
  rw [area] at inner owned own
  exact {
    pc := pc
    back := link
    even := even
    stack := stack
    thread := goroutine
    aligned := place.aligned.1
    held := owned
    used := inner.used
    guard := ⟨place.aligned.2.1, inner.guard⟩
    bound := inner.bound
    barrier := inner.barrier
    code := ⟨place.code _ mem, (inner.loaded _ mem).2⟩
    image := inner.image
    bytesAt := by
      rw [regs.1, regs.2.1, regs.2.2]
      refine ⟨rfl, ?_, own.1, own.2⟩
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact fits
    limit := limit
    room := room }

/-- The parser returns after the last call. -/
theorem Paused.leave (paused : Paused p H V a thread vm flags q sig key method spent m heap)
    {g : Word} {ok : Bool} (goroutine : g = thread) (le : spent ≤ more)
    (done : ParseRegisters heap a.sp g ok method t) :
    Returned p H a thread (if ok then .ready else .malformed) method more m t := by
  obtain ⟨pc, stack, tg, tmem, t10, t11, t12⟩ := done
  exact {
    pc := pc
    stack := stack
    thread := tg.trans goroutine
    method := by
      cases ok
      · exact fun h => by cases h
      exact fun _ => t10
    issue := by
      cases ok
      · exact ⟨t11, t12⟩
      exact ⟨t11, t12⟩
    step := by
      rw [tmem]
      exact step_le paused.step le
    link := by
      rw [tmem]
      exact paused.slots.outer }

/-- What the parser takes from the heap at most. -/
def parseCost (H : GoHeap) (V : Service) : Nat := H.charge 24 + V.fee + V.fee

/-- The two linked words of the error that reports a failed parse. -/
theorem World.error (world : World p H a thread vm flags m) :
    (DataAccess p.readable btcdRV64ErrECDSAParseBase 8 ∧
      DataAccess p.readable (btcdRV64ErrECDSAParseBase + 8) 8) ∧
    readLE m btcdRV64ErrECDSAParseBase 8 = btcdRV64ErrorStringITabBase ∧
    readLE m (btcdRV64ErrECDSAParseBase + 8) 8 = btcdRV64ECDSAParseErrorBase := by
  obtain ⟨span, image⟩ := world.data (btcdRV64ErrECDSAParseBase, btcdRV64ErrECDSAParse)
    (.tail _ (.head _))
  have read := span.mono fun _ h => h.read
  have words := Text.readText (by decide +kernel) image
  have base : btcdRV64ErrECDSAParseBase + BitVec.ofNat 64 0 = btcdRV64ErrECDSAParseBase :=
    BitVec.add_zero _
  refine ⟨⟨⟨by decide, ?_⟩, by decide, read.field 8 8 (by decide)⟩, ?_, ?_⟩
  · have first := read.field 0 8 (by decide)
    rwa [base] at first
  · have first := words 0 8 (by decide)
    rw [base] at first
    exact first.trans (by decide +kernel)
  exact (words 8 8 (by decide)).trans (by decide +kernel)

/-- From the return of the key parse to the end. -/
private theorem Paused.finish
    (paused : Paused p H V a thread vm flags q sig key method spent m t.mem)
    (place : Place p H a thread vm) (deep : Deep V a) (sizes : Sizes q sig key method)
    (pc : t.pc = btcdRV64ParseBaseSigAndPubkeyBase + 252) (stack : t.regs 2 = a.sp)
    (goroutine : t.regs 27 = thread)
    (bit : t.regs 10 &&& 0xff = if keyParses key then 1 else 0)
    (room : spent + V.fee ≤ H.room m) (parses : Ecdsa.Parses p lib H V) :
    Served p lib (Returned p H a thread
      (if keyParses key && signatureParses sig.dropLast then .ready else .malformed) method
      (spent + V.fee) m) t := by
  have mem : (btcdRV64ParseBaseSigAndPubkeyBase, btcdRV64ParseBaseSigAndPubkey) ∈ texts :=
    .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have held := place.held
  have top := deep.top
  have read : Span p.readable a.sp 144 := by
    simpa [word] using held.high (off := 0) (n := 144) held.read (by omega)
  have plain (m : Memory) : readLE m (a.sp + 0) 8 = readLE m a.sp 8 :=
    congrArg (readLE m · 8) (BitVec.add_zero _)
  have run := branchKeyWith (r := t.regs) (paused.inputs.loaded _ mem).2 (place.code _ mem) stack
    (keyParses key) bit read place.aligned.1
  rw [← pc] at run
  refine Served.block run fun u ⟨usp, ug, umem, rest⟩ => ?_
  rw [← umem] at paused
  cases ok : keyParses key with
  | false =>
    rw [ok, ite_eq_right (by decide)] at rest
    obtain ⟨access, tag, obj⟩ := paused.inputs.error
    have ret := parseError (r := u.regs) (.inr rfl) (paused.inputs.loaded _ mem).2
      (place.code _ mem) usp read place.aligned.1 ((plain _).symm.trans paused.slots.link)
      access.1 access.2 tag obj method
    rw [← rest] at ret
    obtain ⟨_, v, path, _, jump, done⟩ := ret
    exact .code (path.tail jump) (.done (paused.leave (ug.trans goroutine) (by omega) done))
  | true =>
    rw [ok, ite_eq_left rfl] at rest
    obtain ⟨upc, ulink, u10, u11, u12⟩ := rest
    rw [← umem] at u10 u11 u12
    have slots := paused.slots
    have call : (btcdRV64ECDSASignatureParsesBase, btcdRV64ECDSASignatureParses) ∈ texts :=
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    have small := sizes.limit.1
    have caps := sizes.caps.1
    have entry := paused.entry place deep call upc ulink (by decide) usp (ug.trans goroutine)
      paused.inputs.sigAt.dropLast (by rw [List.length_dropLast]; omega)
      ⟨by rw [List.length_dropLast]; omega, caps.2⟩
      ⟨u10.trans slots.derAt.1, by rw [List.length_dropLast]; exact u11.trans slots.derAt.2.1,
        u12.trans slots.derAt.2.2⟩
      (by have := paused.step.grown.room; omega)
    refine (parses.signature _ _ _ entry).bind fun v reply => ?_
    obtain ⟨step, keeps⟩ := parse_keeps reply held paused.inputs.used deep
    have last := paused.after place step keeps
    obtain ⟨access, tag, obj⟩ := last.inputs.error
    have ret := parseResultWith (r := v.regs) (last.inputs.loaded _ mem).2 (place.code _ mem)
      reply.stack read place.aligned.1 ((plain _).symm.trans last.slots.link) access.1 access.2
      tag obj method last.slots.method _ reply.bit
    rw [← show v.pc = btcdRV64ParseBaseSigAndPubkeyBase + 270 from reply.pc] at ret
    obtain ⟨_, w, path, _, jump, done⟩ := ret
    exact .code (path.tail jump) (.done (last.leave reply.thread le_rfl done))

/-- Every run of the parser returns the result of the checks. -/
theorem parser_run (entered : Entered a thread vm q key.length sig.length s)
    (inputs : Inputs p H V a thread vm flags q sig key s.mem) (place : Place p H a thread vm)
    (deep : Deep V a) (sizes : Sizes q sig key method) (room : parseCost H V ≤ H.room s.mem)
    (boxes : Boxes p lib H) (parses : Ecdsa.Parses p lib H V) :
    Served p lib (Returned p H a thread (parsed flags sig key) method (parseCost H V) s.mem) s := by
  unfold parseCost at room ⊢
  have mem : (btcdRV64ParseBaseSigAndPubkeyBase, btcdRV64ParseBaseSigAndPubkey) ∈ texts :=
    .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have held := place.held
  have top := deep.top
  have check := deep.check
  have inner := place.callee (k := 48) (d := 0) (n := 72) (by omega) (by omega) (by decide)
  have read : Span p.readable a.sp 144 := by
    simpa [word] using held.high (off := 0) (n := 144) held.read (by omega)
  have plain (m : Memory) : readLE m (a.sp + 0) 8 = readLE m a.sp 8 :=
    congrArg (readLE m · 8) (BitVec.add_zero _)
  refine Served.block (entered.split inputs place deep sizes) fun t ⟨asked, first⟩ => ?_
  have input := first.inputs.callee (k := 48) (d := 0) (n := 72) held (by omega) (by omega)
  refine (signatureEncoding_run asked input.toWorld inner input.sigAt (Nat.le_refl _)
    sizes.limit.1 (by have := first.step.grown.room; omega) boxes).bind fun u checked => ?_
  obtain ⟨step, keeps, usp⟩ := checked.keeps held first.inputs.used deep
  have second := first.after place step keeps
  unfold parsed
  have issue := checked.outcome
  cases broken : fault flags sig with
  | some failure =>
    rw [broken] at issue
    have ret := derParser (r := u.regs) (second.inputs.loaded _ mem).2 (place.code _ mem) usp
      ⟨place.aligned.1, by simpa using read.field 0 8 (by decide)⟩
      ((plain _).symm.trans second.slots.link) issue.1
    rw [← show u.pc = btcdRV64ParseBaseSigAndPubkeyBase + 222 from checked.pc] at ret
    obtain ⟨_, v, path, _, jump, vpc, vsp, vg, vmem, _, v11, v12⟩ := ret
    refine .code (path.tail jump) (.done ?_)
    exact {
      pc := vpc
      stack := vsp
      thread := vg.trans checked.thread
      method := fun h => by cases h
      issue := by
        rw [vmem, v12]
        exact ⟨v11, (issue.since first.step.grown).2⟩
      step := by
        rw [vmem]
        exact step_le second.step (by omega)
      link := by
        rw [vmem]
        exact second.slots.outer }
  | none =>
    rw [broken] at issue
    refine Served.block (second.next place deep checked.pc usp checked.thread issue.1)
      fun v ⟨asked, third⟩ => ?_
    have input := third.inputs.callee (k := 48) (d := 0) (n := 72) held (by omega) (by omega)
    refine (keyEncoding_run asked input.toWorld inner (Nat.le_refl _)).bind fun w checked => ?_
    obtain ⟨step, keeps, wsp⟩ := checked.keeps held third.inputs.used deep
    have fourth := third.after place step keeps
    have slots := fourth.slots
    have run := policyParse (r := w.regs) (fourth.inputs.loaded _ mem).2 (place.code _ mem) wsp
      checked.outcome.1 slots.keyAt.1 slots.keyAt.2.1 slots.keyAt.2.2 read place.aligned.1
    rw [← show w.pc = btcdRV64ParseBaseSigAndPubkeyBase + 238 from checked.pc] at run
    refine Served.block run fun x ⟨xpc, xsp, xg, xlink, xmem, x10, x11, x12⟩ => ?_
    rw [← xmem] at fourth
    have call : (btcdRV64ECDSAPubKeyParsesBase, btcdRV64ECDSAPubKeyParses) ∈ texts :=
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    have entry := fourth.entry place deep call xpc xlink (by decide) xsp
      (xg.trans checked.thread) fourth.inputs.keyAt sizes.limit.2 sizes.caps.2 ⟨x10, x11, x12⟩
      (by have := fourth.step.grown.room; omega)
    refine (parses.key _ _ _ entry).bind fun y reply => ?_
    obtain ⟨step, keeps⟩ := parse_keeps reply held fourth.inputs.used deep
    have fifth := fourth.after place step keeps
    refine (fifth.finish place deep sizes reply.pc reply.stack reply.thread reply.bit (by omega)
      parses).mono fun z done => ?_
    have cost : 0 + H.charge 24 + 0 + V.fee + V.fee = H.charge 24 + V.fee + V.fee := by omega
    rw [cost] at done
    exact done

end BtcLean.Impl.ISA.RV64.SigParse
