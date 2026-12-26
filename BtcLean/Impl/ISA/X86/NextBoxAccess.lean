import BtcLean.Impl.ISA.X86.ErrorRuntime
import BtcLean.Impl.ISA.X86.NextMalformedAccess

/-!
  # Checked x86-64 calls constructing the malformed-push error

  The linked Next code receives a concatenated string, builds a local
  three-word value and calls convT. The existing runtime contracts
  supply the two results and preserve protected memory.

  Checked claims:
  * The checked caller stores code 27 and the two string words.
  * The checked CALL saves the matching continuation and enters convT.
  * Both helper entries and the checked path between them occur in
    order, ending with the boxed error at the correct continuation.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead Apart readLE_store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 16384

variable {p : Permissions}

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

/-- Every byte returned or read by the two error helpers has a
canonical user address and ordinary read permission. -/
def ErrorReadable (p : Permissions) (a : Word) : Prop :=
  a.toNat < 2 ^ 47 ∧ p.readable a

/-- A response at the mapped concatenation entry returns to Next.
A checked trace then reaches the mapped conversion entry with the
local error value. Each helper can read its pushed return address. -/
def ViaError (p : Permissions) (respond : State → Option State) (why : PushFailure)
    (s t : State) : Prop :=
  ∃ a b, s.pc = btcdAMD64ConcatString4Base ∧
    Mapped btcdAMD64ConcatString4Base btcdAMD64ConcatString4 s.mem ∧
    readLE s.mem (s.regs 4) 8 = afterConcat why ∧ UserSpan p.readable (s.regs 4) 8 ∧
    respond s = some a ∧ a.pc = afterConcat why ∧ CheckedTrace p a b ∧
    b.pc = btcdAMD64ConvTBase ∧ Mapped btcdAMD64ConvTBase btcdAMD64ConvT b.mem ∧
    readLE b.mem (b.regs 4) 8 = afterBox why ∧ UserSpan p.readable (b.regs 4) 8 ∧
    b.regs 0 = errorType btcdAMD64ErrorITab ∧
    b.regs 3 = a.regs 4 + 80 ∧ ErrorValueAt b.mem (b.regs 3) (a.regs 0) (a.regs 3) ∧
    respond b = some t

/-- Every continuation after concatstring4 passes the type from the linked
itab and a pointer to code 27 and the two returned words to runtime.convT.
The CALL pushes the matching return address outside that value. -/
theorem checked_box (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (why : PushFailure)
    (ex : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size)
    (save : UserSpan p.writable (r 4 - 8) 8)
    (write : UserSpan p.writable (r 4 + 80) 24)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (text : DisjointRead (r 4) 104 btcdAMD64NextBase btcdAMD64Next.size) :
    CheckedArrives p ⟨afterConcat why, r, f, m, fs⟩ (fun t => t.pc = btcdAMD64ConvTBase ∧
      t.mem = store64 (errorValue m (r 4) (r 0) (r 3)) (r 4 - 8) (afterBox why) ∧
      t.regs 4 = r 4 - 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = errorType btcdAMD64ErrorITab ∧ t.regs 3 = r 4 + 80 ∧
      ErrorValueAt t.mem (t.regs 3) (r 0) (r 3)) := by
  have code := mapped_store (off := 80) (n := 8) (v := 27) text (by decide) mapped
  have ptr := mapped_store (off := 88) (n := 8) (v := r 0) text (by decide) code
  have len := mapped_store (off := 96) (n := 8) (v := r 3) text (by decide) ptr
  have hd : UserSpan p.writable (r 4 + 80) 8 := by simpa using write.field 0 8 (by decide)
  have fst : UserSpan p.writable (r 4 + 88) 8 := by
    simpa [BitVec.add_assoc] using write.field 8 8 (by decide)
  have snd : UserSpan p.writable (r 4 + 96) 8 := by
    simpa [BitVec.add_assoc] using write.field 16 8 (by decide)
  cases why <;> dsimp only [afterConcat] <;> x86_block mapped <;> simp only [zeroAdd] <;>
    refine ⟨hd, ?_⟩ <;> x86_block code <;> simp only [zeroAdd] <;>
    refine ⟨fst, ?_⟩ <;> x86_block ptr <;> simp only [zeroAdd] <;>
    refine ⟨snd, ?_⟩ <;>
    x86_block len <;> simp only [zeroAdd] <;>
    exact ⟨save, by dsimp only; decide, _, .refl, rfl, rfl,
       rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, saved_fields ..⟩

/-- From a reached string call, any runtime satisfying the two contracts
yields the boxed error at the right PC and preserves the protected frame
outside the local scratch area. -/
theorem checked_box_of_concat {respond : State → Option State} {protect : Word → Prop}
    {start s : State} {sp bp g fs : Word} {op : UInt8} {why : PushFailure} {heap : Memory}
    (ex : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size)
    (save : UserSpan p.writable (sp - 8) 8) (linkRead : UserSpan p.readable (sp - 8) 8)
    (write : UserSpan p.writable (sp + 80) 24)
    (runtime : ErrorRuntime respond protect (ErrorReadable p) start sp bp g fs)
    (checked : CheckedTrace p start s)
    (pc : s.pc = btcdAMD64ConcatString4Base) (seg : s.fsBase = fs)
    (pushed : s.mem = store64 heap (sp - 8) (afterConcat why))
    (args : ConcatArgs heap sp bp g 0 0 op why s.regs)
    (names : Names heap btcdAMD64OpcodesBase amdData)
    (perm : Permitted (ErrorReadable p) amdData)
    (concat : Mapped btcdAMD64ConcatString4Base btcdAMD64ConcatString4 s.mem)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next s.mem)
    (box : Mapped btcdAMD64ConvTBase btcdAMD64ConvT s.mem)
    (code : Span protect btcdAMD64NextBase btcdAMD64Next.size)
    (callee : Span protect btcdAMD64ConvTBase btcdAMD64ConvT.size)
    (localArea : Span protect (sp + 80) 24) (access : UserSpan p.readable (sp + 80) 24)
    (slot : Span protect (sp - 8) 8)
    (text : DisjointRead sp 104 btcdAMD64NextBase btcdAMD64Next.size)
    (boxSafe : DisjointRead (sp - 8) 112 btcdAMD64ConvTBase btcdAMD64ConvT.size) :
    ∃ t, ViaError p respond why s t ∧ t.pc = afterBox why ∧
      t.regs 4 = sp ∧ t.regs 5 = bp ∧ t.regs 14 = g ∧ t.fsBase = fs ∧
      t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ Outside protect (sp - 8) 112 s.mem t.mem ∧
      PackedError protect (ErrorReadable p) t.mem (t.regs 0)
        (message s.mem (strings s.regs)) := by
  have path : Through step (ErrorCall respond) start s := Through.native checked.reaches
  obtain ⟨buf, inputs⟩ := args.input names perm
  obtain ⟨stack, base, thread, lo, hi, _⟩ := args
  have link : readLE s.mem (s.regs 4) 8 = afterConcat why := by
    rw [pushed, stack, readLE_store64]
  obtain ⟨⟨q, r, f, m, segment⟩, first,
    ⟨dest, frameEq, rbp, goroutine, segEq, low, high, kept⟩, made⟩ :=
    (runtime s path stack base thread seg lo hi why).1 pc link concat buf inputs
  dsimp only at dest frameEq rbp goroutine segEq low high kept made
  rw [link] at dest
  rw [seg] at segEq
  subst q segment
  rw [stack, BitVec.sub_add_cancel] at frameEq
  have toLocal := path.tail (c := ⟨afterConcat why, r, f, m, fs⟩)
    (.inr ⟨.inl ⟨pc, concat⟩, first⟩)
  obtain ⟨_, b, between, entry, memory, rsp, bp', bg, bseg, l, h, ty, src, value⟩ :=
    checked_box r f m fs why ex (by rwa [frameEq]) (by rwa [frameEq])
      (kept.mapped code mapped) (by rwa [frameEq])
  rw [frameEq] at memory rsp src
  have toBox := toLocal.trans (Through.native between.reaches)
  have ra : readLE b.mem (b.regs 4) 8 = afterBox why := by
    rw [memory, rsp, readLE_store64]
  have writes : Framed m b.mem (sp - 8) 112 := by
    rw [memory]
    exact saved_frame _ _ _ _ _
  have valid := writes.mapped boxSafe (kept.mapped callee box)
  have bb := bp'.trans (rbp.trans base)
  have gg := bg.trans (goroutine.trans thread)
  have ll := l.trans (low.trans lo)
  have hh := h.trans (high.trans hi)
  obtain ⟨t, second, ⟨ret, out, tb, tg, tf, tl, th, saved⟩, copied⟩ :=
    (runtime b toBox rsp bb gg bseg ll hh why).2 entry ra valid ty src (by rwa [src])
      (r 0) (r 3) made.1 ⟨s, _, pc, inputs, first, rfl, rfl⟩ value
  have str : MadeString protect (ErrorReadable p) s.mem b.mem (strings s.regs) (r 0) (r 3) := by
    rw [memory]
    have store : Framed (errorValue m sp (r 0) (r 3))
        (store64 (errorValue m sp (r 0) (r 3)) (sp - 8) (afterBox why)) (sp - 8) 8 :=
      fun _ _ safe => safe.read_store _ _
    exact (made.framed (error_framed m sp (r 0) (r 3)) localArea).framed store slot
  rw [rsp, BitVec.sub_add_cancel] at out
  refine ⟨t, ?_, ret.trans ra, out, tb.trans bb,
    tg.trans gg, tf.trans bseg, tl.trans ll, th.trans hh, outside_of_calls kept writes saved,
    str.packed copied⟩
  exact ⟨⟨afterConcat why, r, f, m, fs⟩, b, pc, concat, link, by rwa [stack],
    first, rfl, between, entry, valid, ra, by rwa [rsp], ty,
    by dsimp only; rwa [frameEq], value, second⟩

end BtcLean.Impl.ISA.X86.Next
