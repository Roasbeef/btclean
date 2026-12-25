import BtcLean.Impl.ISA.ScriptStack
import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.X86.GoCopies
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.GoStage

/-!
  # The runtime copy of slice records on x86-64

  btcd removes an item below the top of a script stack with a copy of the
  records above it. The compiler turns the copy into a call of
  runtime.typedslicecopy. With the write barrier off the function checks the
  two lengths and calls runtime.memmove.

  Checked claims:
  * Every run copies the records, also when the two ranges overlap. Apart from
    the runtime only the destination changes.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped readText)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The write barrier is off. -/
def Quiet (p : Permissions) (I : Word → Prop) (start : Memory) : Prop :=
  Span (fun x => p.readable x ∧ I x) btcdAMD64Barrier 4 ∧ readLE start btcdAMD64Barrier 4 = 0

/-- The flag of the write barrier during a routine. -/
theorem Quiet.now {p : Permissions} {H : GoHeap} {a : StackArea} {g : Word} {I : Word → Prop}
    {start m : Memory} (h : Quiet p I start) (f : GoFrame p H a g I start m) :
    readLE m btcdAMD64Barrier 4 = 0 := (f.read (h.1.mono fun _ r => r.2)).trans h.2

/-- The low byte of the flag, which the runtime tests. -/
theorem Quiet.byte {p : Permissions} {H : GoHeap} {a : StackArea} {g : Word} {I : Word → Prop}
    {start m : Memory} (h : Quiet p I start) (f : GoFrame p H a g I start m) :
    readLE m btcdAMD64Barrier 1 = 0 := by
  have eq := h.now f
  simp only [readLE] at eq ⊢
  bv_decide

namespace SliceCopy

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64TypedSliceCopyBase

/-- The frame of the function. It spills no argument while the barrier is off. -/
abbrev layout : Layout := ⟨56, 0⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g src dst link : Word}
  {depth nd ns k : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- What the function needs from its surroundings. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- Permitted addresses are canonical. -/
  user : Canonical p
  /-- The code of the function. -/
  code : Linked p I start (here, btcdAMD64TypedSliceCopy)
  /-- The code of runtime.memmove. -/
  move : Linked p I start (btcdAMD64MemmoveBase, btcdAMD64Memmove)
  /-- The library serves runtime.memmove. -/
  copies : Copies p lib H
  /-- The descriptor of the element type. -/
  type : Constant p I start (btcdAMD64ByteSliceTypeBase, btcdAMD64ByteSliceType)
  /-- The write barrier is off. -/
  quiet : Quiet p I start

/-- A slice record has 24 bytes. -/
theorem width {m : Memory} (h : Mapped btcdAMD64ByteSliceTypeBase btcdAMD64ByteSliceType m) :
    readLE m btcdAMD64ByteSliceTypeBase 8 = 24 := by
  have eq := readText (by decide) h 0 8 (by decide)
  rw [show btcdAMD64ByteSliceTypeBase + BitVec.ofNat 64 0 = btcdAMD64ByteSliceTypeBase from
    BitVec.add_zero _] at eq
  exact eq.trans (by decide +kernel)

/-- The function computes the number of bytes and calls runtime.memmove. -/
theorem ask (h : Kept p H layout sp g depth I start first [(56, 8, link)] 0 s.mem)
    (needs : Needs p lib H I start) (deep : 8 ≤ depth) (run : Runs here (sp + word 56) g s)
    (type : s.regs 0 = btcdAMD64ByteSliceTypeBase) (dstAt : s.regs 3 = dst)
    (srcAt : s.regs 7 = src) (dstLen : s.regs 1 = word nd) (srcLen : s.regs 6 = word ns)
    (count : min nd ns = k) (some' : 0 < k) (small : nd < 2 ^ 31 ∧ ns < 2 ^ 31) (ne : src ≠ dst) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(56, 8, link)] 0 m ∧
      Enters btcdAMD64MemmoveBase (here + 120) sp g m u ∧ u.regs 0 = dst ∧ u.regs 3 = src ∧
      u.regs 1 = word (24 * k) := by
  have user := needs.user
  have code := needs.code
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have bp : ∀ a : Word, a + word 56 - 8 = a + word 48 := fun a => below_frame a 48
  have down : ∀ a : Word, a + word 48 - word 48 = a := fun a => below_words' a 48
  refine from_pc run.pc ?_
  x86_block text
  simp only [Runs.stack run, bp]
  refine Kept.put user h code 48 8 (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  go_forget h [(56, 8, link)]
  have int {a : Nat} (few : a < 2 ^ 31) : (word a).toInt = a := by
    rw [word, ← BitVec.ofInt_natCast, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  have rest {r : Nat → Word} {f : Flags} (stack : r 4 = sp) (thread : r 14 = g) (low : r 46 = 0)
      (high : r 47 = 0) (r0 : r 0 = s.regs 0) (r3 : r 3 = dst) (r7 : r 7 = src)
      (r1 : r 1 = word k) {m : Memory}
      (h : Kept p H layout sp g depth I start first [(56, 8, link)] 0 m)
      (text : Mapped here btcdAMD64TypedSliceCopy m) :
      CheckedArrives p ⟨here + 15, r, f, m, s.fsBase⟩ fun u => ∃ m,
        Kept p H layout sp g depth I start first [(56, 8, link)] 0 m ∧
        Enters btcdAMD64MemmoveBase (here + 120) sp g m u ∧ u.regs 0 = dst ∧ u.regs 3 = src ∧
        u.regs 1 = word (24 * k) := by
    have run : Runs (here + 15) sp g ⟨here + 15, r, f, m, s.fsBase⟩ :=
      ⟨rfl, stack, thread, low, high⟩
    have some'' : (word k == 0) = false := by
      rw [beq_eq_false_iff_ne]
      intro zero
      have := (word_eq_iff (a := k) (b := 0) (by omega) (by decide)).mp zero
      omega
    go_step text run [r1]
    rw [some'', ite_eq_right (by decide)]
    go_step text run [r3, r7]
    rw [ite_eq_right (by simpa using ne)]
    go_step text run [r1, stack]
    go_put user code h text 40 8 (word k) rfl
    go_step text run [r0, type, width (needs.type.now h.frame)]
    have flag : here + 11858800#64 = btcdAMD64Barrier := by decide
    refine ⟨user.read (by simpa using needs.type.1.field 0 8 (by decide)), ?_⟩
    rw [flag, needs.quiet.byte h.frame, ite_eq_left (by decide)]
    refine ⟨user.read (by
      simpa using (needs.quiet.1.mono fun _ r => r.1).field 0 1 (by decide)), ?_⟩
    go_step text run [r1, r3, r7, stack]
    have total : word k * 24 = word (24 * k) := by
      rw [Nat.mul_comm, word, word, BitVec.ofNat_mul]
      rfl
    go_forget h [(56, 8, link)]
    exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
      ⟨⟨by dsimp only; decide, rfl, thread, low, high⟩, rfl⟩, rfl, rfl, total⟩
  x86_block text 15
  rw [srcLen, dstLen, int small.1, int small.2]
  by_cases less : (ns : Int) < nd
  · rw [ite_eq_left (by simpa using less)]
    refine rest ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h text
    exacts [below_words' sp 48, run.thread, run.low, run.high, rfl, dstAt, srcAt,
      congrArg word (show ns = k by omega)]
  rw [ite_eq_right (by simpa using less)]
  refine rest ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h text
  exacts [below_words' sp 48, run.thread, run.low, run.high, rfl, dstAt, srcAt,
    dstLen.trans (congrArg word (by omega))]

/-- The function returns after the move. -/
theorem leave (h : Kept p H layout sp g depth I start first [(56, 8, link)] 0 s.mem)
    (needs : Needs p lib H I start) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + 120) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 64) g u ∧ u.mem = s.mem := by
  have user := needs.user
  have ex := needs.code.1
  have text := needs.code.now h.frame
  dsimp only at text ex
  have ret : readLE s.mem (sp + 56#64) 8 = link := h.holds (56, 8, link) (.head _)
  refine from_pc run.pc ?_
  go_step text run [ret]
  exact ⟨h.get user 40 8 (by decide), h.get user 48 8 (by decide), h.get user 56 8 (by decide),
    canonical, ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

/-- Every copy of at least one record writes the bytes of the source to the
destination. -/
theorem copy_run (enter : GoEnter p H depth 8 here btcdAMD64TypedSliceCopy I start s)
    (needs : Needs p lib H I start) (deep : 64 ≤ depth)
    (type : s.regs 0 = btcdAMD64ByteSliceTypeBase) (dstAt : s.regs 3 = dst)
    (srcAt : s.regs 7 = src) (dstLen : s.regs 1 = word nd) (srcLen : s.regs 6 = word ns)
    (count : min nd ns = k) (some' : 0 < k) (small : nd < 2 ^ 31 ∧ ns < 2 ^ 31) (ne : src ≠ dst)
    (own : GoOwned p H ⟨s.regs 4, depth, 8⟩ I dst (24 * k) s.mem)
    (source : Source p H ⟨s.regs 4, depth, 8⟩ s.mem src (24 * k)) :
    Served p lib (fun t => Back s t ∧
      GoEffect p writerAssert H (s.regs 4) [(dst, 24 * k)] 0 s.mem t.mem ∧
      ∀ i, i < 24 * k → t.mem (dst + word i) = s.mem (src + word i)) s := by
  obtain ⟨sp, rfl, run, b, close⟩ := Stage.place (L := layout) (d := depth - 56)
    (rs := [(dst, 24 * k)]) enter (show 56 + (depth - 56) ≤ depth by omega) (by decide)
  have fits : layout.top ≤ 56 + 8 := by decide
  have inner := own.callee (k := 56) (d := depth - 56) enter.frame (by dsimp only; omega) fits
  have below := source.callee (k := 56) (d := depth - 56) enter.frame.held
    (by dsimp only; omega) fits
  refine .block (ask b.kept needs (by omega) run type dstAt srcAt dstLen srcLen count some' small
    ne) fun u ⟨m, k1, at_, u0, u3, u1⟩ => ?_
  have size : (u.regs 1).toNat = 24 * k := by
    rw [u1, word, BitVec.toNat_ofNat]
    omega
  have b1 := b.turn k1
  have own1 := inner.after k1.effect.grown
  have hidden := at_.hidden b1.kept.frame (by omega)
  refine (needs.copies I start u
    (at_.enter b1.kept.frame needs.move (by omega) (by decide) (by decide))
    (by rw [u3, size]; exact source.1) (by rw [u0, size]; exact own.write)
    (by
      rw [u0, size]
      exact (at_.owned b1.kept.frame (d := 0) (slots := 8) (by omega) (by decide) own1).off)).run
    fun t ⟨back, moved⟩ => ?_
  rw [u0, u3] at moved
  have writes : Changes [(dst, 24 * k)] u.mem t.mem := by
    rw [moved]
    exact .framed (by rw [← size]; exact LegacyBuffer.move_frame _ _ _ _)
      (List.mem_singleton_self _)
  have e : GoEffect p writerAssert H (s.regs 4 - word layout.frame) [(dst, 24 * k)] 0 m t.mem := by
    simpa using (hidden.mono (by simp)).trans ((own1.after hidden.grown).own
      (List.mem_singleton_self _) writes)
  have b2 := b1.step e (fun _ mem => mem) fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact own1
  refine .block (leave (s := t) (first := t.mem) (depth := depth - 56) (start := start) (I := I)
    b2.kept needs enter.canonical (at_.back back))
    fun v ⟨run, same⟩ => .done ?_
  rw [← same] at b2
  have ⟨back, effect⟩ := close b2 run
  refine ⟨back, effect.wider le_rfl fun x _ off r mem => ?_, fun i hi => ?_⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact off r mem
    obtain rfl := List.mem_singleton.mp mem
    exact Nat.zero_le _
  rw [same, moved, LegacyBuffer.move_byte i (by rwa [size])]
  exact (hidden.kept _ ((k1.source below).2.1.2 i hi) nofun).trans (k1.same below i hi)

end SliceCopy

end BtcLean.Impl.ISA.X86
