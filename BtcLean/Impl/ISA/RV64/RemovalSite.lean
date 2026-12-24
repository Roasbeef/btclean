import BtcLean.Impl.ISA.GoStack
import BtcLean.Impl.ISA.RV64.DeletionEntry
import BtcLean.Impl.ISA.RV64.PushEncoding

/-!
  # The surroundings of one RV64 removeSignature call

  btcd removes a signature from the script code before it signs. The routine
  encodes the signature as a push and then deletes every occurrence of that
  push. This module names the addresses of one call and the facts that both
  steps rely on.

  Checked claims:
  * The facts survive every step that spares the bytes outside the stack area.
  * They give the entry condition of pushEncoding and of findAndDelete.
-/

namespace BtcLean.Impl.ISA.RV64.Removal

open BtcLean.Script (pushEncoding)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)

/-- The addresses of one call. -/
structure Call where
  /-- The base of the 56-byte frame. -/
  sp : Word
  /-- The current goroutine. -/
  thread : Word
  /-- The return link. -/
  back : Word
  /-- The first byte of the script. -/
  src : Word
  /-- The capacity of the script slice. -/
  cap : Nat
  /-- The first byte of the signature. -/
  ptr : Word

/-- The stack area of the call. It covers the frames of both callees, the
frame and the argument slots. -/
def Call.area (c : Call) : StackArea := ⟨c.sp, 128, 96⟩

/-- All linked code of the call. -/
def texts : List (Word × Array (BitVec 8)) :=
  (btcdRV64RemoveSignatureBase, btcdRV64RemoveSignature) :: (Push.texts ++ Deletion.texts)

/-- The facts of one call that do not depend on the memory. -/
structure Frame (p : Permissions) (H : GoHeap) (c : Call) (size width : Nat) : Prop where
  /-- The link is even. -/
  even : c.back &&& ~~~1 = c.back
  /-- The frame is aligned. -/
  aligned : c.sp.toNat % 8 = 0
  /-- The stack area is available. -/
  held : c.area.Held p H
  /-- The stack bound is aligned. -/
  guard : (c.thread + 16).toNat % 8 = 0
  /-- The script fits its capacity, which is a valid Go slice capacity. -/
  room : size ≤ c.cap ∧ c.cap < 2 ^ 63
  /-- The script length is in the range of the byte routines. -/
  small : size < 2 ^ 31
  /-- The signature is within the element limit. -/
  limit : width ≤ 520
  /-- All linked code is executable. -/
  code : ∀ t ∈ texts, TextAccess p t.1 t.2.size

/-- The memory facts that hold during the whole call. -/
structure Env (p : Permissions) (H : GoHeap) (c : Call) (code sig : List UInt8) (m : Memory) :
    Prop where
  /-- The runtime's view of the stack. -/
  used : c.area.Used H m
  /-- The stack bound of the goroutine. -/
  guard : Span (c.area.Input p H m) (c.thread + 16) 8
  /-- The stack has room. -/
  bound : (readLE m (c.thread + 16) 8).toNat + 128 ≤ c.sp.toNat
  /-- The script bytes belong to the caller. -/
  script : Span (c.area.Input p H m) c.src code.length
  /-- The script slice holds the script. -/
  bytes : Stored c.src code m
  /-- The signature bytes belong to the caller. -/
  owned : Span (c.area.Input p H m) c.ptr sig.length
  /-- The signature slice holds the signature. -/
  payload : Stored c.ptr sig m
  /-- The processor flag selects the scalar comparison. -/
  flag : c.area.Input p H m vectorFlag ∧ m vectorFlag = 0
  /-- The byte type descriptor. -/
  type : Span (c.area.Input p H m) btcdRV64ByteTypeBase btcdRV64ByteType.size ∧
    Mapped btcdRV64ByteTypeBase btcdRV64ByteType m
  /-- The code. -/
  loaded : ∀ t ∈ texts, Span (H.Safe c.sp m) t.1 t.2.size ∧ Mapped t.1 t.2 m

/-- The registers at the entry. -/
structure Entry (c : Call) (code sig : List UInt8) (s : State) : Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = btcdRV64RemoveSignatureBase
  /-- The return link. -/
  back : s.regs 1 = c.back
  /-- The caller's stack pointer. -/
  stack : s.regs 2 = c.sp + 56
  /-- The goroutine. -/
  thread : s.regs 27 = c.thread
  /-- The script slice. -/
  slice : s.regs 10 = c.src ∧ s.regs 11 = word code.length ∧ s.regs 12 = word c.cap
  /-- The signature slice. Its capacity is not used. -/
  needle : s.regs 13 = c.ptr ∧ s.regs 14 = word sig.length

variable {p : Permissions} {H : GoHeap} {c : Call} {code sig : List UInt8} {m heap : Memory}
  {x : Word} {spent size width : Nat} {s : State}

/-- No executable byte lies in the stack area. -/
theorem Frame.text (frame : Frame p H c size width) {t : Word × Array (BitVec 8)}
    (mem : t ∈ texts) : Span c.area.Off t.1 t.2.size :=
  ⟨(frame.code t mem).2.1, Deletion.codeApart frame.held.write (frame.code t mem).2⟩

/-- Every step keeps the facts of the call. -/
theorem Env.after (env : Env p H c code sig m) (frame : Frame p H c size width)
    (step : c.area.Step H spent m heap) : Env p H c code sig heap := by
  have wide {b : Word} {k : Nat} (h : Span (c.area.Input p H m) b k) :
      Span (c.area.Input p H heap) b k := h.mono fun _ h => h.after step
  exact {
    used := env.used.after step
    guard := wide env.guard
    bound := by rw [step.read env.guard]; exact env.bound
    script := wide env.script
    bytes := fun i hi => (step.byte (env.script.2 i hi)).trans (env.bytes i hi)
    owned := wide env.owned
    payload := fun i hi => (step.byte (env.owned.2 i hi)).trans (env.payload i hi)
    flag := ⟨env.flag.1.after step, (step.byte env.flag.1).trans env.flag.2⟩
    type := ⟨wide env.type.1, fun i hi =>
      (step.byte (env.type.1.2 i hi)).trans (env.type.2 i hi)⟩
    loaded := fun t mem => by
      obtain ⟨span, image⟩ := env.loaded t mem
      exact ⟨span.mono fun _ safe => safe.grown step.grown, fun i hi =>
        (step.kept _ (span.2 i hi) ((frame.text mem).2 i hi)).trans (image i hi)⟩ }

/-- The addresses of the call of pushEncoding. -/
def Call.push (c : Call) : Push.Call :=
  ⟨c.sp - word 88, c.thread, btcdRV64RemoveSignatureBase + 68, c.ptr⟩

private theorem push_text {t : Word × Array (BitVec 8)} (mem : t ∈ Push.texts) : t ∈ texts :=
  List.mem_cons_of_mem _ (List.mem_append_left _ mem)

private theorem find_text {t : Word × Array (BitVec 8)} (mem : t ∈ Deletion.texts) :
    t ∈ texts := List.mem_cons_of_mem _ (List.mem_append_right _ mem)

/-- The facts give the entry condition of pushEncoding. -/
theorem Env.push (env : Env p H c code sig s.mem) (frame : Frame p H c size sig.length)
    (pc : s.pc = btcdRV64PushEncodingBase)
    (back : s.regs 1 = btcdRV64RemoveSignatureBase + 68) (stack : s.regs 2 = c.sp)
    (thread : s.regs 27 = c.thread)
    (slice : s.regs 10 = c.ptr ∧ s.regs 11 = word sig.length)
    (room : H.charge (pushEncoding sig).length ≤ H.room s.mem) :
    Push.Entry p H c.push sig s := by
  have held := frame.held
  have deep : H.floor + 128 ≤ c.sp.toNat := held.deep
  have low := StackArea.below_nat (sp := c.sp) (k := 88) (by omega)
  have fits : 112 ≤ 88 + c.area.top := by change 112 ≤ 88 + 96; decide
  have inner : 88 ≤ c.area.depth := by change 88 ≤ 128; decide
  have top : c.push.sp + 88 = c.sp := BitVec.sub_add_cancel _ _
  exact {
    pc := pc
    back := back
    even := show (btcdRV64RemoveSignatureBase + 68 : Word) &&& ~~~1 =
      btcdRV64RemoveSignatureBase + 68 by decide
    stack := stack.trans top.symm
    thread := thread
    slice := slice
    aligned := by
      have even := frame.aligned
      change (c.sp - word 88).toNat % 8 = 0
      rw [low]
      omega
    write := held.low held.write inner fits
    read := held.low held.read inner fits
    area := (env.used.callee (d := 0) held inner fits).area
    records := fun x mine => held.off_low (held.records x mine) inner fits
    guard := ⟨frame.guard, env.guard.mono fun _ h => h.read⟩
    bound := by
      have bound := env.bound
      rw [top]
      change (readLE s.mem (c.thread + 16) 8).toNat < _
      omega
    source := env.owned.mono fun _ h => h.read
    apart := held.apart_low (env.owned.mono fun _ h => h.away) inner fits
    owned := env.owned.mono fun _ h => held.safe h.safe inner
    bytes := env.payload
    limit := frame.limit
    type := ⟨env.type.2, env.type.1.mono fun _ h => h.read,
      held.apart_low (env.type.1.mono fun _ h => h.away) inner fits⟩
    code := fun t mem => ⟨frame.code t (push_text mem),
      (env.loaded t (push_text mem)).1.mono fun _ safe => held.safe safe inner,
      (env.loaded t (push_text mem)).2⟩
    room := room }

/-- The addresses of the call of findAndDelete for a pattern in a buffer. -/
def Call.find (c : Call) (buf : Word) : Deletion.Call :=
  ⟨c.sp - word 120, c.thread, btcdRV64RemoveSignatureBase + 84, c.src, c.cap, buf⟩

/-- A buffer that holds the push of the signature. It was free before. -/
structure Pattern (p : Permissions) (H : GoHeap) (c : Call) (sig : List UInt8) (buf : Word)
    (m : Memory) : Prop where
  /-- The buffer can be read. -/
  read : Span p.readable buf (pushEncoding sig).length
  /-- It lies outside the stack area. -/
  away : Span c.area.Off buf (pushEncoding sig).length
  /-- A runtime call leaves it alone. -/
  safe : Span (H.Safe c.sp m) buf (pushEncoding sig).length
  /-- It holds the push. -/
  bytes : Stored buf (pushEncoding sig) m

private theorem find_area (sp : Word) : sp - word 120 - 8 = sp - word 128 := by
  rw [BitVec.sub_sub]
  rfl

/-- The permissions of the call of findAndDelete. -/
theorem Env.find_frame {buf : Word} (env : Env p H c code sig m)
    (frame : Frame p H c code.length sig.length) (pattern : Pattern p H c sig buf m) :
    Deletion.Frame p (c.find buf) code.length (pushEncoding sig).length := by
  have held := frame.held
  have deep : H.floor + 128 ≤ c.sp.toNat := held.deep
  have low := StackArea.below_nat (sp := c.sp) (k := 120) (by omega)
  have fits : 176 ≤ 128 + c.area.top := by change 176 ≤ 128 + 96; decide
  have area {P : Word → Prop} (h : Span P (c.sp - word 128) (128 + 96)) :
      Span P ((c.find buf).sp - 8) 176 := by
    change Span P (c.sp - word 120 - 8) 176
    rw [find_area]
    exact held.low h (Nat.le_refl _) fits
  have clear {b : Word} {k : Nat} (h : Span c.area.Off b k) :
      DisjointRead ((c.find buf).sp - 8) 176 b k := by
    change DisjointRead (c.sp - word 120 - 8) 176 b k
    rw [find_area]
    exact held.apart_low h (Nat.le_refl _) fits
  have size := Spend.signaturePush_length frame.limit
  have limit := frame.limit
  exact {
    aligned := by
      have even := frame.aligned
      change (c.sp - word 120).toNat % 8 = 0
      rw [low]
      omega
    even := show (btcdRV64RemoveSignatureBase + 84 : Word) &&& ~~~1 =
      btcdRV64RemoveSignatureBase + 84 by decide
    write := area held.write
    read := area held.read
    script := env.script.mono fun _ h => h.read
    pattern := pattern.read
    guard := ⟨frame.guard, env.guard.mono fun _ h => h.read⟩
    flag := env.flag.1.read
    room := frame.room
    small := ⟨frame.small, by rw [size]; split_ifs <;> omega⟩
    positive := by rw [size]; split_ifs <;> omega
    code := fun t mem => frame.code t (find_text mem)
    scriptAway := clear (env.script.mono fun _ h => h.away)
    patternAway := clear pattern.away
    guardAway := clear (env.guard.mono fun _ h => h.away)
    flagAway := clear ⟨by decide, fun i hi => by
      obtain rfl : i = 0 := by omega
      rw [show vectorFlag + BitVec.ofNat 64 0 = vectorFlag from BitVec.add_zero _]
      exact env.flag.1.away⟩ }

/-- What the runtime knows about the call of findAndDelete. -/
theorem Env.find_owned {buf : Word} (env : Env p H c code sig m)
    (frame : Frame p H c code.length sig.length) (pattern : Pattern p H c sig buf m)
    (room : H.charge code.length ≤ H.room m) :
    Deletion.Owned H m (c.find buf) code.length (pushEncoding sig).length := by
  have held := frame.held
  have fits : 176 ≤ 128 + c.area.top := by change 176 ≤ 128 + 96; decide
  have safe {x : Word} (h : H.Safe c.sp m x) : H.Safe (c.find buf).sp m x :=
    held.safe h (by change 120 ≤ 128; decide)
  exact {
    area := by
      change Span (H.live m) (c.sp - word 120 - 8) 176
      rw [find_area]
      exact (env.used.callee held (k := 128) (d := 0) (Nat.le_refl _) fits).area.mono
        fun _ safe => safe.live
    records := fun x mine => by
      change 176 ≤ (x - (c.sp - word 120 - 8)).toNat
      rw [find_area]
      exact held.off_low (held.records x mine) (Nat.le_refl _) fits
    slots := (env.used.callee held (k := 120) (d := 0) (n := 168) (by change 120 ≤ 128; decide)
      (by change 168 ≤ 120 + 96; decide)).area
    script := env.script.mono fun _ h => safe h.safe
    pattern := pattern.safe.mono fun _ h => safe h
    guard := env.guard.mono fun _ h => safe h.safe
    flag := safe env.flag.1.safe
    code := fun t mem => (env.loaded t (find_text mem)).1.mono fun _ h => safe h
    room := room }

/-- The registers at the entry of findAndDelete. -/
theorem Env.find_entry {buf : Word} (env : Env p H c code sig s.mem)
    (frame : Frame p H c code.length sig.length) (pattern : Pattern p H c sig buf s.mem)
    (pc : s.pc = btcdRV64FindAndDeleteBase)
    (back : s.regs 1 = btcdRV64RemoveSignatureBase + 84) (stack : s.regs 2 = c.sp)
    (thread : s.regs 27 = c.thread)
    (slice : s.regs 10 = c.src ∧ s.regs 11 = word code.length ∧ s.regs 12 = word c.cap)
    (needle : s.regs 13 = buf ∧ s.regs 14 = word (pushEncoding sig).length) :
    Deletion.Entry p (c.find buf) code (pushEncoding sig) s := by
  have held := frame.held
  have deep : H.floor + 128 ≤ c.sp.toNat := held.deep
  have low := StackArea.below_nat (sp := c.sp) (k := 120) (by omega)
  have alloc {t : Word × Array (BitVec 8)} (mem : t ∈ Deletion.allocTexts) : t ∈ texts := by
    refine push_text ?_
    simp only [Deletion.allocTexts, Push.texts, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    exact .inr (mem.imp_right .inl)
  exact {
    pc := pc
    back := back
    stack := stack.trans (BitVec.sub_add_cancel _ _).symm
    thread := thread
    slice := slice
    needle := needle
    bytes := env.bytes
    push := pattern.bytes
    guard := by
      have bound := env.bound
      change (readLE s.mem (c.thread + 16) 8).toNat < (c.sp - word 120).toNat
      rw [low]
      omega
    flag := env.flag.2
    loaded := fun t mem => (env.loaded t ((List.mem_append.mp mem).elim find_text alloc)).2
    exec := fun t mem => frame.code t (alloc mem)
    type := ⟨env.type.2, env.type.1.mono fun _ h => h.read, by
      change DisjointRead (c.sp - word 120 - 8) 176 _ _
      rw [find_area]
      exact held.apart_low (env.type.1.mono fun _ h => h.away) (Nat.le_refl _)
        (by change 176 ≤ 128 + 96; decide)⟩ }

end BtcLean.Impl.ISA.RV64.Removal
