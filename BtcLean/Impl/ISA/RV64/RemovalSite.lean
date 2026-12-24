import BtcLean.Impl.ISA.RV64.RemovalEntry

/-!
  # The second callee of RV64 removeSignature

  The routine deletes every occurrence of the signature push with
  findAndDelete. The pattern lies in the buffer that pushEncoding returned.

  Checked claims:
  * The facts of the call and the pattern give the entry condition of
    findAndDelete.
-/

namespace BtcLean.Impl.ISA.RV64.Removal

open BtcLean.Script (pushEncoding)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)

variable {p : Permissions} {H : GoHeap} {c : Call} {code sig : List UInt8} {m heap : Memory}
  {x : Word} {spent size width : Nat} {s : State}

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
