import BtcLean.Impl.ISA.ScriptStack
import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.RV64.GoMove
import BtcLean.Impl.ISA.RV64.MethodTactic

/-!
  # The runtime copy of slice records on RV64

  btcd removes an item below the top of a script stack with a copy of the
  records above it. The compiler turns the copy into a call of
  runtime.typedslicecopy. With the write barrier off the function checks the
  two lengths and calls runtime.memmove.

  Checked claims:
  * Every run copies the records, also when the two ranges overlap. Apart from
    the runtime only the destination changes.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped readText)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The write barrier is off. -/
def Quiet (p : Permissions) (I : Word → Prop) (start : Memory) : Prop :=
  Span (fun x => p.readable x ∧ I x) btcdRV64Barrier 4 ∧ readLE start btcdRV64Barrier 4 = 0

/-- The flag of the write barrier during a routine. -/
theorem Quiet.now {p : Permissions} {H : GoHeap} {a : StackArea} {g : Word} {I : Word → Prop}
    {start m : Memory} (h : Quiet p I start) (f : GoFrame p H a g I start m) :
    readLE m btcdRV64Barrier 4 = 0 := (f.read (h.1.mono fun _ r => r.2)).trans h.2

/-- The low byte of the flag, which the runtime tests. -/
theorem Quiet.byte {p : Permissions} {H : GoHeap} {a : StackArea} {g : Word} {I : Word → Prop}
    {start m : Memory} (h : Quiet p I start) (f : GoFrame p H a g I start m) :
    readLE m btcdRV64Barrier 1 = 0 := by
  have eq := h.now f
  simp only [readLE] at eq ⊢
  bv_decide

namespace SliceCopy

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdRV64TypedSliceCopyBase

/-- The frame of the function. It spills no argument while the barrier is off. -/
abbrev layout : Layout := ⟨56, 0⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g src dst link : Word}
  {depth nd ns k : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- What the function needs from its surroundings. -/
structure Needs (p : Permissions) (lib : Library) (I : Word → Prop) (start : Memory) : Prop where
  /-- The code of the function. -/
  code : Linked p I start (here, btcdRV64TypedSliceCopy)
  /-- The trampoline to the function. -/
  jump : Linked p I start (btcdRV64TypedSliceCopyTrampolineBase, btcdRV64TypedSliceCopyTrampoline)
  /-- The code of runtime.memmove. -/
  move : Linked p I start (btcdRV64MemmoveBase, btcdRV64Memmove)
  /-- The library serves runtime.memmove. -/
  moves : Moves p lib
  /-- The descriptor of the element type. -/
  type : Constant p I start (btcdRV64ByteSliceTypeBase, btcdRV64ByteSliceType)
  /-- The write barrier is off. -/
  quiet : Quiet p I start

/-- A slice record has 24 bytes. -/
theorem width {m : Memory} (h : Mapped btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType m) :
    readLE m btcdRV64ByteSliceTypeBase 8 = 24 := by
  have eq := readText (by decide) h 0 8 (by decide)
  rw [show btcdRV64ByteSliceTypeBase + BitVec.ofNat 64 0 = btcdRV64ByteSliceTypeBase from
    BitVec.add_zero _] at eq
  exact eq.trans (by decide +kernel)

/-- The function computes the number of bytes and calls runtime.memmove. -/
theorem ask (h : Kept p H layout sp g depth I start first [] 0 s.mem)
    (needs : Needs p lib I start) (run : Runs here (sp + word 56) g s) (back : s.regs 1 = link)
    (type : s.regs 10 = btcdRV64ByteSliceTypeBase) (dstAt : s.regs 11 = dst)
    (srcAt : s.regs 13 = src) (dstLen : s.regs 12 = word nd) (srcLen : s.regs 14 = word ns)
    (count : min nd ns = k) (some' : 0 < k) (small : nd < 2 ^ 31 ∧ ns < 2 ^ 31) (ne : src ≠ dst) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(0, 8, link)] 0 m ∧
      Enters btcdRV64MemmoveBase (here + 90) sp g m u ∧ u.regs 10 = dst ∧ u.regs 11 = src ∧
      u.regs 12 = word (24 * k) := by
  have code := needs.code
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_save code h text run 56 back
  have int {a : Nat} (few : a < 2 ^ 31) : (word a).toInt = a := by
    rw [word, ← BitVec.ofInt_natCast, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  have rest {r : Nat → Word} {m : Memory} (stack : r 2 = sp) (thread : r 27 = g)
      (r10 : r 10 = s.regs 10) (r11 : r 11 = dst) (r13 : r 13 = src) (r14 : r 14 = word k)
      (h : Kept p H layout sp g depth I start first [(0, 8, link)] 0 m)
      (text : Mapped here btcdRV64TypedSliceCopy m) :
      CheckedArrives p ⟨here + 16, r, m⟩ fun u => ∃ m,
        Kept p H layout sp g depth I start first [(0, 8, link)] 0 m ∧
        Enters btcdRV64MemmoveBase (here + 90) sp g m u ∧ u.regs 10 = dst ∧ u.regs 11 = src ∧
        u.regs 12 = word (24 * k) := by
    have run : Runs (here + 16) sp g ⟨here + 16, r, m⟩ := ⟨rfl, stack, thread⟩
    have some'' : (word k == 0) = false := by
      rw [beq_eq_false_iff_ne]
      intro zero
      have value := congrArg BitVec.toNat zero
      rw [word, BitVec.toNat_ofNat] at value
      change _ = 0 at value
      omega
    rv_step text run [r14]
    rw [some'', ite_eq_right (by decide)]
    rv_step text run [r11, r13]
    rw [ite_eq_right (by simpa using ne.symm)]
    rv_step text run [r14, stack]
    rv_put code h text 48 (word k) rfl
    rv_step text run [r10, r14, type, width (needs.type.now h.frame)]
    have flag : here + 10621544#64 = btcdRV64Barrier := by decide
    rw [flag, needs.quiet.byte h.frame, ite_eq_left (by decide)]
    refine ⟨⟨by decide, by simpa using needs.type.1.field 0 8 (by decide)⟩, ⟨Nat.mod_one _, by
      simpa using (needs.quiet.1.mono fun _ r => r.1).field 0 1 (by decide)⟩, ?_⟩
    rv_step text run [r11, r13, stack]
    have total : word k * 24 = word (24 * k) := by
      rw [Nat.mul_comm, word, word, BitVec.ofNat_mul]
      rfl
    rv_forget h [(0, 8, link)]
    exact ⟨_, .refl, _, h, ⟨⟨rfl, stack, thread⟩, rfl, rfl⟩, rfl, rfl, total⟩
  rv_step text run [srcLen, dstLen]
  rw [int small.1, int small.2]
  by_cases less : (ns : Int) < nd
  · rw [ite_eq_left (by simpa using less)]
    exact rest rfl run.thread rfl dstAt srcAt (srcLen.trans (congrArg word (by omega))) h text
  rw [ite_eq_right (by simpa using less)]
  rv_step text 16 run [dstLen]
  exact rest rfl run.thread rfl dstAt srcAt (congrArg word (by omega)) h text

/-- The function returns after the move. -/
theorem leave (h : Kept p H layout sp g depth I start first [(0, 8, link)] 0 s.mem)
    (needs : Needs p lib I start) (even : link &&& ~~~1 = link) (run : Runs (here + 90) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem := by
  have ex := needs.code.1
  have text := needs.code.now h.frame
  dsimp only at text ex
  have ⟨back, read⟩ := h.saved (link := link) (.head _)
  refine from_pc run.pc ?_
  rv_step text run [back, even]
  exact ⟨h.get 48 8 (by decide) rfl (by decide) (by decide), read, ⟨rfl, rfl, run.thread⟩,
    trivial⟩

/-- Every copy of at least one record writes the bytes of the source to the
destination. -/
theorem copy_run (enter : GoEnter p H depth 8 here btcdRV64TypedSliceCopy I start s)
    (needs : Needs p lib I start) (deep : 56 ≤ depth)
    (type : s.regs 10 = btcdRV64ByteSliceTypeBase) (dstAt : s.regs 11 = dst)
    (srcAt : s.regs 13 = src) (dstLen : s.regs 12 = word nd) (srcLen : s.regs 14 = word ns)
    (count : min nd ns = k) (some' : 0 < k) (small : nd < 2 ^ 31 ∧ ns < 2 ^ 31) (ne : src ≠ dst)
    (own : GoOwned p H ⟨s.regs 2, depth, 8⟩ I dst (24 * k) s.mem)
    (source : Source p H ⟨s.regs 2, depth, 8⟩ s.mem src (24 * k)) :
    Served p lib (fun t => Back s t ∧
      GoSpent H (s.regs 2) [(dst, 24 * k)] 0 s.mem t.mem ∧
      ∀ i, i < 24 * k → t.mem (dst + word i) = s.mem (src + word i)) s := by
  obtain ⟨sp, rfl, run, b, close⟩ := Stage.place (L := layout) (d := depth - 56)
    (rs := [(dst, 24 * k)]) enter (show 56 + (depth - 56) ≤ depth by omega) (by decide)
  have fits : layout.top ≤ 56 + 8 := by decide
  have inner := own.callee (k := 56) (d := depth - 56) enter.frame (by dsimp only; omega) fits
  have below := source.callee (k := 56) (d := depth - 56) enter.frame.held
    (by dsimp only; omega) fits
  refine .block (ask b.kept needs run rfl type dstAt srcAt dstLen srcLen count some' small ne)
    fun u ⟨m, k1, at_, u10, u11, u12⟩ => ?_
  have size : (u.regs 12).toNat = 24 * k := by
    rw [u12, word, BitVec.toNat_ofNat]
    omega
  have b1 := b.turn k1
  have own1 := inner.after k1.effect.grown
  refine needs.moves.run {
      pc := at_.run.pc
      loaded := by rw [at_.mem]; exact needs.move.now b1.kept.frame
      even := by rw [at_.link]; decide
      read := by rw [u11, size]; exact source.1
      write := by rw [u10, size]; exact own.write } fun t reply => ?_
  have moved := reply.mem
  rw [u10, u11, at_.mem] at moved
  have writes : Changes [(dst, 24 * k)] m t.mem := by
    rw [moved]
    exact .framed (by rw [← size]; exact LegacyBuffer.move_frame _ _ _ _)
      (List.mem_singleton_self _)
  have b2 := b1.step (own1.spend writes) (fun q mem => ⟨q, mem, .refl q⟩) fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact own1
  refine .block (leave b2.kept needs enter.even ⟨reply.pc.trans at_.link,
    reply.stack.trans at_.run.stack, reply.thread.trans at_.run.thread⟩)
    fun v ⟨run, same⟩ => .done ?_
  rw [← same] at b2
  have ⟨back, effect⟩ := close b2 run
  refine ⟨back, ⟨effect.grown, fun x safe off => effect.kept x safe fun r mem => ?_⟩,
    fun i hi => ?_⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact off r mem
    obtain rfl := List.mem_singleton.mp mem
    exact Nat.zero_le _
  rw [same, moved, LegacyBuffer.move_byte i (by rwa [size])]
  exact below.still k1.effect (k1.clear (below.grown k1.effect.grown)) i hi

/-- The linked trampoline jumps to the function. -/
theorem jump {m : Memory} {u : State} {ret : Word} {top : Nat} {a : StackArea}
    (needs : Needs p lib I start) (f : GoFrame p H a g I start m) (top' : a = ⟨sp, depth, top⟩)
    (at_ : Enters btcdRV64TypedSliceCopyTrampolineBase ret sp g m u) :
    CheckedArrives p u fun t => Enters here ret sp g m t ∧ ∀ i, i ≠ 31 → t.regs i = u.regs i := by
  subst top'
  have ex := needs.jump.1
  have text := needs.jump.now f
  rw [← at_.mem] at text
  dsimp only at text ex
  refine from_pc at_.run.pc ?_
  rv_block text
  exact ⟨_, .refl, ⟨⟨rfl, at_.run.stack, at_.run.thread⟩, at_.link, at_.mem⟩,
    fun i ne => by simp [Btcd.RiscV.put, ne]⟩

end SliceCopy

end BtcLean.Impl.ISA.RV64.Method
