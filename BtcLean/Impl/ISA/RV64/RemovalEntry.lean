import BtcLean.Impl.ISA.RV64.RemovalEnv

/-!
  # The first callee of RV64 removeSignature

  The routine encodes the signature as a push before it deletes every
  occurrence of that push.

  Checked claims:
  * The facts survive every step that spares the bytes outside the stack area.
  * They give the entry condition of pushEncoding.
-/

namespace BtcLean.Impl.ISA.RV64.Removal

open BtcLean.Script (pushEncoding)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)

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

/-- The code of pushEncoding is part of the linked code of the call. -/
theorem push_text {t : Word × Array (BitVec 8)} (mem : t ∈ Push.texts) : t ∈ texts :=
  List.mem_cons_of_mem _ (List.mem_append_left _ mem)

/-- The code of findAndDelete is part of the linked code of the call. -/
theorem find_text {t : Word × Array (BitVec 8)} (mem : t ∈ Deletion.texts) :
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

end BtcLean.Impl.ISA.RV64.Removal
