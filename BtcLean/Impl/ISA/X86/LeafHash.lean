import BtcLean.Impl.ISA.X86.ReturnHash
import BtcLean.Impl.ISA.X86.TaprootStage
import BtcLean.Impl.ISA.X86.TaprootVerifyEntry
import BtcLean.Impl.ISA.X86.TreeTools

/-!
  # The blocks of btcd's leaf hash on x86-64

  tapLeafHash writes the leaf version and the script with its length to a
  buffer, passes the bytes to TaggedHash, and copies the hash to its frame and
  then to the result area of its caller. Each block between two calls is
  symbolic.

  Checked claims:
  * Each block sets the argument registers of the call that follows it.
  * The last block returns the hash in the result area.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The parts of the stack that the function may change: its frame, and the
result and the spill slots above the return address. -/
def leafArea : List (Nat × Nat) := [(0, 128), (128, 64)]

/-- The linked address of the function. -/
abbrev leaf : Word := btcdAMD64TapLeafHashBase

/-- The words that the function saves. -/
abbrev leafFields (link kind src len cap : Word) : Fields :=
  [(168, 8, src), (184, 8, cap), (176, 8, len), (160, 1, kind), (120, 8, link)]

/-- The state of the function in its frame. -/
abbrev InLeaf := ReadyIn 192 leafArea

/-- The state of the function with its buffer. -/
abbrev OnLeaf := StageIn 192 leafArea

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link kind src len cap o d : Word}
  {D depth e fee cost size most : Nat} {I : Word → Prop} {start : Memory} {s : State} {l : Fields}
  {post : State → Prop} {msg : List UInt8}

/-- The prologue saves the arguments, and the function asks for a buffer. -/
theorem leafEnter (user : Canonical p) (code : Linked p I start (leaf, btcdAMD64TapLeafHash))
    (h : GoLocals writerAssert p H ⟨S, D, 64⟩ g I start start [(0, 64)] [] 0 s.mem)
    (deep : 136 ≤ D) (call : Calls leaf link S g s) (kindAt : s.regs 0 &&& 0xff = kind) :
    CheckedArrives p s fun u =>
      InLeaf p H (S - word 128) g (D - 128) I start start
        (Calls btcdAMD64NewObjectBase (leaf + 78) (S - word 128) g)
        (leafFields link kind (s.regs 3) (s.regs 1) (s.regs 7)) 0 u ∧
        u.regs 0 = GoType.buffer.base := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have less : (S - 8).toNat = S.toNat - 8 := StackArea.below_nat (k := 8) (by omega)
  have bp : S - 8 - 8 = S - word 128 + word 112 := by simp only [word]; bv_decide
  have base : S - word 128 + word 112 - 112 = S - word 128 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 128, D - 128, 192⟩ g I start start leafArea
      [(120, 8, link)] 0 s.mem := opened call h 128 (by omega) rfl
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine put user low code 112 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have seat := seat.forget (l' := [(120, 8, link)]) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, base]
  refine put user seat code 160 1 (of_decide_eq_true rfl) (by decide)
    (fun q => (read_low q _ _).trans kindAt) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 176 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 184 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 168 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  x86_block text
  simp only [zeroAdd, addZero]
  refine putPair user seat code 128 ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩ (by decide)
    fun m6 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putPair user seat code 144 ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩ (by decide)
    fun m7 seat text => ?_
  x86_block text
  exact ⟨below user seat.frame (by omega), by dsimp only; decide, _, .refl,
    .asked seat (by omega) (enters% run) (by decide),
    by change _ + _ = _; decide⟩

/-- The function writes the leaf version. -/
theorem leafKind (user : Canonical p) (code : Linked p I start (leaf, btcdAMD64TapLeafHash))
    (h : OnLeaf p H sp g depth I start o (Runs (leaf + 78) sp g) (leafFields link kind src len cap)
      cost size msg s) (deep : 8 ≤ depth) (arg : s.regs 0 = o) :
    CheckedArrives p s fun u =>
      OnLeaf p H sp g depth I start o (Calls btcdAMD64BufferWriteByteBase (leaf + 101) sp g)
        ((80, 8, o) :: leafFields link kind src len cap) cost size msg u ∧ u.regs 0 = o ∧
        (u.regs 3).truncate 8 = kind.truncate 8 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack, arg]
  refine keep user h.seat code 80 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have kindAt : readLE m0 (sp + 160) 1 = kind := seat.locals.holds (160, 1, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, kindAt]
  exact ⟨load user seat (by decide), below user seat.locals.frame deep, by dsimp only; decide, _,
    .refl, asks seat deep h.short (enters% run) (by decide), arg, rfl⟩

/-- The function writes the script with its length. -/
theorem leafScript (user : Canonical p) (code : Linked p I start (leaf, btcdAMD64TapLeafHash))
    (h : OnLeaf p H sp g depth I start o (Runs (leaf + 101) sp g)
      ((80, 8, o) :: leafFields link kind src len cap) cost size msg s) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      OnLeaf p H sp g depth I start o (Calls btcdAMD64WriteVarBytesBase (leaf + 144) sp g)
        ((80, 8, o) :: leafFields link kind src len cap) cost size msg u ∧
        u.regs 0 = btcdAMD64WriterITabBase ∧ u.regs 3 = o ∧ u.regs 1 = 0 ∧ u.regs 7 = src ∧
        u.regs 6 = len ∧ u.regs 8 = cap := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 80) 8 = o := h.know (80, 8, _) (by field_mem)
  have a1 : readLE s.mem (sp + 168) 8 = src := h.know (168, 8, _) (by field_mem)
  have a2 : readLE s.mem (sp + 176) 8 = len := h.know (176, 8, _) (by field_mem)
  have a3 : readLE s.mem (sp + 184) 8 = cap := h.know (184, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, a0, a1, a2, a3]
  exact ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide),
    h.get user (by decide), below user h.seat.locals.frame deep, by dsimp only; decide, _, .refl,
    asks h.seat deep h.short (enters% run) (by decide), by change _ + _ = _; decide, rfl, rfl, rfl,
    rfl, rfl⟩

/-- A store to the frame that also keeps the slice of the buffer. -/
private theorem keepBuffer {pc w ptr cap fs : Word} {r : Nat → Word} {f : Flags} {m : Memory}
    (user : Canonical p)
    (h : Seat writerAssert p H ⟨sp, depth, 192⟩ g I start leafArea o l cost msg m)
    (buffer : GoBuffer p H ⟨sp, depth, 192⟩ I start o ptr cap msg m)
    (linked : Linked p I start (leaf, btcdAMD64TapLeafHash)) (off : Nat)
    (avoid : Avoid l [(off, 8)] 192) (fits : Within [(off, 8)] leafArea)
    (run : ∀ q, Seat writerAssert p H ⟨sp, depth, 192⟩ g I start leafArea o ((off, 8, w) :: l) cost
      msg q → GoBuffer p H ⟨sp, depth, 192⟩ I start o ptr cap msg q →
      Mapped leaf btcdAMD64TapLeafHash q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post)
    (inner : off + 8 ≤ 192 := by decide) :
    UserSpan p.writable (sp + word off) 8 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 m (sp + word off) w, fs⟩ post := by
  have next := h.save (w := w) off 8 avoid fits inner (Scan.read_eight _ _ _)
  have frame := h.locals.frame
  have away : ∀ r ∈ [(off, 8)], r.1 + r.2 ≤ 192 := by simpa using inner
  exact ⟨user.write (frame.held.high frame.held.write inner), run _ next
    (buffer.after (h.locals.stored off 8 w inner)
      (buffer.head.parts (rs := [(off, 8)]) frame away)
      (buffer.data.parts (rs := [(off, 8)]) frame away)) (linked.now next.locals.frame)⟩

/-- The function passes the bytes of the buffer to TaggedHash. -/
theorem leafMessage {ptr room : Word} (user : Canonical p)
    (code : Linked p I start (leaf, btcdAMD64TapLeafHash))
    (tag : Constant p I start (btcdAMD64TapLeafTagBase, btcdAMD64TapLeafTag))
    (h : OnLeaf p H sp g depth I start o (Runs (leaf + 144) sp g) [(80, 8, o), (120, 8, link)] cost
      size msg s) (deep : 8 ≤ depth)
    (buffer : GoBuffer p H ⟨sp, depth, 192⟩ I start o ptr room msg s.mem) :
    CheckedArrives p s fun u =>
      OnLeaf p H sp g depth I start o (Calls btcdAMD64TaggedHashBase (leaf + 261) sp g)
        [(88, 8, ptr), (104, 8, room), (96, 8, word msg.length), (80, 8, o), (120, 8, link)] cost
        size msg u ∧
        GoBuffer p H ⟨sp, depth, 192⟩ I start o ptr room msg u.mem ∧
        u.regs 0 = btcdAMD64TapLeafTextBase ∧ u.regs 3 = 7 ∧ u.regs 1 = 7 ∧
        u.regs 7 = sp + 88 ∧ u.regs 6 = 1 ∧ u.regs 8 = 1 := by
  have run := h.run
  refine from_pc run.pc ?_
  have frame := h.seat.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have cell : readLE s.mem (sp + 80) 8 = o := h.know (80, 8, _) (by field_mem)
  have base := buffer.holds.base
  have len := buffer.holds.size
  have roomy := buffer.holds.room
  have unread := buffer.holds.unread
  have entry (off : Nat) (fits : off + 8 ≤ 40) : UserSpan p.readable (o + word off) 8 :=
    user.read (buffer.head.read.field off 8 fits)
  x86_block text
  simp only [zeroAdd, run.stack, cell, len, unread]
  refine ⟨h.get user (by decide), entry 8 (by decide), entry 24 (by decide), ?_⟩
  rw [ite_eq_right (by
    simpa using fun zero => BitVec.eq_of_toNat_eq (by simpa [word] using zero.symm))]
  obtain ⟨⟨g0, g1, g2⟩, w0, w1, w2⟩ := tag_words user .leaf tag frame
  dsimp only [TapTag.x86] at g0 g1 g2 w0 w1 w2
  x86_block text
  simp only [zeroAdd, addZero, run.stack, base, roomy]
  rw [show leaf + (169#64 + (7#64 + 8373744)) = btcdAMD64TapLeafTagBase by decide,
    show leaf + (169#64 + (7#64 + (7#64 + 8373745))) = btcdAMD64TapLeafTagBase + 8 by decide,
    show leaf + (169#64 + (7#64 + (7#64 + (7#64 + 8373746)))) = btcdAMD64TapLeafTagBase + 16 by
      decide, w0, w1, w2, show word msg.length - 0 = word msg.length from BitVec.sub_zero _,
    show room - 0 = room from BitVec.sub_zero _,
    show ptr + (0 &&& (-room).sshiftRight 63) = ptr by simp]
  refine ⟨g0, g1, g2, by simpa [word] using entry 0 (by decide), entry 16 (by decide),
    keepBuffer user h.seat buffer code 96 (of_decide_eq_true rfl) (by decide)
      fun q0 seat buffer text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  refine keepBuffer user seat buffer code 104 (of_decide_eq_true rfl) (by decide)
    fun q1 seat buffer text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine keepBuffer user seat buffer code 88 (of_decide_eq_true rfl) (by decide)
    fun q2 seat buffer text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  exact ⟨below user seat.locals.frame deep, by dsimp only; decide, _, .refl,
    asks seat deep h.short (enters% run) (by decide),
    buffer.after (pushed seat.locals.frame deep) (fun _ no => by cases no)
      (fun _ no => by cases no), rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The function copies the hash to its frame and to the result area, and
returns. -/
theorem leafReturn (user : Canonical p) (code : Linked p I start (leaf, btcdAMD64TapLeafHash))
    (h : InLeaf p H sp g depth I start start (Runs (leaf + 261) sp g) l cost s)
    (at_ : (120, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47)
    (own : GoOwned p H ⟨sp, depth, 192⟩ I (s.regs 0) 32 s.mem) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧
      ShaReply.argument u.mem (sp + word 128) 32 = ShaReply.argument s.mem (s.regs 0) 32 ∧
      GoLocals writerAssert p H ⟨sp, depth, 192⟩ g I start start leafArea [] cost u.mem := by
  return_hash s sp user code h own canonical at_ 48 128 120 192

end BtcLean.Impl.ISA.X86.Taproot
