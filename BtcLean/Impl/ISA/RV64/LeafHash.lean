import BtcLean.Impl.ISA.RV64.JoinWindow
import BtcLean.Impl.ISA.RV64.LoopFrame
import BtcLean.Impl.ISA.RV64.ReadyCall
import BtcLean.Impl.ISA.RV64.TaprootAnnexOption
import BtcLean.Impl.ISA.RV64.TreeTools
import BtcLean.Impl.ISA.TaprootVerifier

/-!
  # The blocks of btcd's leaf hash on RV64

  tapLeafHash writes the leaf version and the script with its length to a
  buffer. It passes the bytes to TaggedHash and copies the result to the
  result area of its caller. The area starts eight bytes above the stack
  pointer of the caller.

  Checked claims:
  * Each block between two calls sets the argument registers of the next call.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The parts of the stack that the function may change: its frame, and the
result and the spill slots above the saved address of the caller. -/
def leafArea : List (Nat × Nat) := [(0, 120), (128, 64)]

/-- The linked address of the function. -/
abbrev leaf : Word := btcdRV64TapLeafHashBase

/-- The words that the function saves. -/
abbrev leafFields (link kind src len cap : Word) : Fields :=
  [(168, 8, src), (184, 8, cap), (176, 8, len), (160, 1, kind), (0, 8, link)]

/-- The state of the function in its frame. -/
abbrev InLeaf := ReadyIn 192 leafArea

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link kind src len cap o d : Word}
  {D depth e fee cost size most : Nat} {I : Word → Prop} {start : Memory} {s : State} {l : Fields}
  {post : State → Prop} {msg : List UInt8}

/-- A stored byte is the low byte of the word. -/
theorem read_low (m : Memory) (a w : Word) : readLE (storeLE 1 m a w) a 1 = w &&& 0xff := by
  simp only [storeLE, readLE, BitVec.add_zero, Nat.mul_zero]
  bv_decide

/-- The prologue saves the arguments. -/
theorem leafEnter (code : Linked p I start (leaf, btcdRV64TapLeafHash))
    (h : GoLocals writerAssert p H ⟨S, D, 72⟩ g I start start [(8, 64)] [] 0 s.mem)
    (deep : 120 ≤ D) (pc : s.pc = leaf) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (kindAt : s.regs 10 &&& 0xff = kind) :
    CheckedArrives p s fun u =>
      InLeaf p H (S - word 120) g (D - 120) I start start (leaf + 64)
        (leafFields link kind (s.regs 11) (s.regs 12) (s.regs 13)) 0 u ∧
        u.regs 5 = S - word 120 + word 128 ∧ u.regs 6 = S - word 120 + word 128 + 32 := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 120, D - 120, 192⟩ g I start start leafArea [] 0
      s.mem := h.deeper (k := 120) deep rfl
  have base : S + -120 = S - word 120 := (BitVec.sub_eq_add_neg _ _).symm
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut seat code (List.forall_mem_nil _) (by decide) (by decide) fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut (seat.forget (List.forall_mem_nil _)) code (List.forall_mem_nil _) (by decide)
    (by decide) fun m1 seat text => ?_
  rv_window text ex
  refine put seat code 160 1 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun q => (read_low q _ _).trans kindAt) fun m2 seat text => ?_
  rv_window text ex
  refine put seat code 176 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  refine put seat code 184 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  rv_window text ex
  refine put seat code 168 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  rv_until text ex 64
  exact ⟨_, .refl, ⟨rfl, rfl, thread, seat⟩, rfl, rfl⟩

/-- The function asks for a buffer. -/
theorem leafObject (code : Linked p I start (leaf, btcdRV64TapLeafHash))
    (h : InLeaf p H sp g depth I start start (leaf + 64 + 38) l cost s) :
    CheckedArrives p s fun u =>
      InLeaf p H sp g depth I start start btcdRV64NewObjectTrampolineBase l cost u ∧
        u.regs 1 = leaf + 114 ∧ u.regs 10 = GoType.buffer.base := by
  refine from_pc (h.pc.trans (by decide : leaf + 64 + 38 = leaf + 102)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  exact ⟨_, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl,
    by change _ + _ = _; decide, by change _ + _ = _; decide⟩

/-- The state of the function with its buffer. -/
abbrev OnLeaf := StageIn 192 leafArea

/-- The function writes the leaf version. -/
theorem leafKind (code : Linked p I start (leaf, btcdRV64TapLeafHash))
    (h : OnLeaf p H sp g depth I start o (leaf + 114) (leafFields link kind src len cap) cost size
      msg s) (arg : s.regs 10 = o) :
    CheckedArrives p s fun u =>
      OnLeaf p H sp g depth I start o btcdRV64BufferWriteByteTrampolineBase
        ((88, 8, o) :: leafFields link kind src len cap) cost size msg u ∧
        u.regs 1 = leaf + 124 ∧ u.regs 10 = o ∧ u.regs 11 = kind := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack, arg]
  refine keep h.seat code 88 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have kindAt : readLE m0 (sp + 160) 1 = kind := seat.locals.holds (160, 1, _) (by field_mem)
  rv_window text ex
  simp only [h.stack, kindAt]
  exact ⟨load seat (by decide), _, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat,
    h.short⟩, by change _ + _ = _; decide, arg, rfl⟩

/-- The function writes the script with its length. -/
theorem leafScript (code : Linked p I start (leaf, btcdRV64TapLeafHash))
    (h : OnLeaf p H sp g depth I start o (leaf + 124)
      ((88, 8, o) :: leafFields link kind src len cap) cost size msg s) :
    CheckedArrives p s fun u =>
      OnLeaf p H sp g depth I start o btcdRV64WriteVarBytesBase
        ((88, 8, o) :: leafFields link kind src len cap) cost size msg u ∧
        u.regs 1 = leaf + 146 ∧ u.regs 10 = btcdRV64WriterITabBase ∧ u.regs 11 = o ∧
        u.regs 12 = 0 ∧ u.regs 13 = src ∧ u.regs 14 = len ∧ u.regs 15 = cap := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 88) 8 = o := h.know (88, 8, _) (by field_mem)
  have a1 : readLE s.mem (sp + 168) 8 = src := h.know (168, 8, _) (by field_mem)
  have a2 : readLE s.mem (sp + 176) 8 = len := h.know (176, 8, _) (by field_mem)
  have a3 : readLE s.mem (sp + 184) 8 = cap := h.know (184, 8, _) (by field_mem)
  rv_window text ex
  simp only [h.stack, a0, a1, a2, a3]
  exact ⟨h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, h.seat, h.short⟩, by change _ + _ = _; decide,
    by change _ + _ = _; decide, rfl, rfl, rfl, rfl, rfl⟩

/-- A store to the frame that also keeps the slice of the buffer. -/
private theorem keepBuffer {pc w ptr cap : Word} {r : Nat → Word} {m : Memory}
    (h : Seat writerAssert p H ⟨sp, depth, 192⟩ g I start leafArea o l cost msg m)
    (buffer : GoBuffer p H ⟨sp, depth, 192⟩ I start o ptr cap msg m)
    (linked : Linked p I start (leaf, btcdRV64TapLeafHash)) (off : Nat)
    (avoid : Avoid l [(off, 8)] 192) (fits : Within [(off, 8)] leafArea)
    (slot : Slot 192 (word off) 8)
    (run : ∀ q, Seat writerAssert p H ⟨sp, depth, 192⟩ g I start leafArea o ((off, 8, w) :: l) cost
      msg q → GoBuffer p H ⟨sp, depth, 192⟩ I start o ptr cap msg q →
      Text.Mapped leaf btcdRV64TapLeafHash q → CheckedArrives p ⟨pc, r, q⟩ post)
    (inner : off + 8 ≤ 192 := by decide) :
    DataAccess p.writable (sp + word off) 8 ∧
      CheckedArrives p ⟨pc, r, storeLE 8 m (sp + word off) w⟩ post := by
  have next := h.save (w := w) off 8 avoid fits inner (Scan.read_eight _ _ _)
  have frame := h.locals.frame
  have away : ∀ r ∈ [(off, 8)], r.1 + r.2 ≤ 192 := by simpa using inner
  exact ⟨frame.grant slot, run _ next (buffer.after (h.locals.stored off 8 w inner)
    (buffer.head.parts (rs := [(off, 8)]) frame away)
    (buffer.data.parts (rs := [(off, 8)]) frame away)) (linked.now next.locals.frame)⟩

/-- The function passes the bytes of the buffer to TaggedHash. -/
theorem leafMessage {ptr room : Word} (code : Linked p I start (leaf, btcdRV64TapLeafHash))
    (tag : Constant p I start (btcdRV64TapLeafTagBase, btcdRV64TapLeafTag))
    (h : OnLeaf p H sp g depth I start o (leaf + 146) [(88, 8, o), (0, 8, link)] cost size msg s)
    (buffer : GoBuffer p H ⟨sp, depth, 192⟩ I start o ptr room msg s.mem) :
    CheckedArrives p s fun u =>
      OnLeaf p H sp g depth I start o btcdRV64TaggedHashBase
        [(96, 8, ptr), (112, 8, room), (104, 8, word msg.length), (88, 8, o), (0, 8, link)] cost
        size msg u ∧
        GoBuffer p H ⟨sp, depth, 192⟩ I start o ptr room msg u.mem ∧ u.regs 1 = leaf + 230 ∧
        u.regs 10 = btcdRV64TapLeafTextBase ∧ u.regs 11 = 7 ∧ u.regs 12 = 7 ∧
        u.regs 13 = sp + 96 ∧ u.regs 14 = 1 ∧ u.regs 15 = 1 := by
  refine from_pc h.pc ?_
  have frame := h.seat.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have cell : readLE s.mem (sp + 88) 8 = o := h.know (88, 8, _) (by field_mem)
  have base := buffer.holds.base
  have len := buffer.holds.size
  have roomy := buffer.holds.room
  have unread := buffer.holds.unread
  rv_window text ex
  simp only [h.stack, cell, len, unread]
  have entry (off : Nat) (fits : off + 8 ≤ 40) (even : off % 8 = 0) :
      DataAccess p.readable (o + word off) 8 := by
    refine ⟨?_, buffer.head.read.field off 8 fits⟩
    have := buffer.aligned
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  refine ⟨h.get (by decide), entry 8 (by decide) rfl, entry 24 (by decide) rfl, ?_⟩
  rw [ite_eq_right (by simp)]
  rv_window text ex
  obtain ⟨⟨g0, g1, g2⟩, w0, w1, w2⟩ := tag_words .leaf tag frame
  dsimp only [TapTag.rv64] at g0 g1 g2 w0 w1 w2
  rw [show leaf + (7905442#64 + -1826) = btcdRV64TapLeafTagBase by decide,
    show leaf + (7905450#64 + -1826) = btcdRV64TapLeafTagBase + 8 by decide,
    show leaf + (7905458#64 + -1826) = btcdRV64TapLeafTagBase + 16 by decide, w0, w1, w2]
  simp only [h.stack, base, roomy]
  rw [show word msg.length - 0 = word msg.length from BitVec.sub_zero _,
    show room - 0 = room from BitVec.sub_zero _,
    show ptr + (0 &&& (0 - room).sshiftRight 63) = ptr by simp]
  refine ⟨g0, g1, g2, entry 16 (by decide) rfl, ⟨buffer.aligned, by
    simpa [word] using buffer.head.read.field 0 8 (by decide)⟩,
    keepBuffer h.seat buffer code 104 (of_decide_eq_true rfl) (by decide) (by decide)
      fun q0 seat buffer text => ?_⟩
  rv_window text ex
  simp only [h.stack]
  refine keepBuffer seat buffer code 112 (of_decide_eq_true rfl) (by decide) (by decide)
    fun q1 seat buffer text => ?_
  rv_window text ex
  simp only [h.stack]
  refine keepBuffer seat buffer code 96 (of_decide_eq_true rfl) (by decide) (by decide)
    fun q2 seat buffer text => ?_
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat, h.short⟩, buffer,
    by change _ + _ = _; decide, rfl, rfl, rfl, congrArg (· + 96) h.stack, rfl, rfl⟩

/-- The function copies the hash to its frame. -/
theorem leafReply (code : Linked p I start (leaf, btcdRV64TapLeafHash))
    (h : InLeaf p H sp g depth I start start (leaf + 230) l cost s) (arg : s.regs 10 = d) :
    CheckedArrives p s fun u =>
      InLeaf p H sp g depth I start start (leaf + 238) l cost u ∧ u.regs 10 = d ∧
        u.regs 7 = sp + word 56 ∧ u.regs 6 = d + 32 ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_until text ex 238
  exact ⟨_, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl, arg, congrArg (· + 56) h.stack,
    congrArg (· + 32) arg, rfl⟩

/-- The function copies the hash to the result area. -/
theorem leafResult (code : Linked p I start (leaf, btcdRV64TapLeafHash))
    (h : InLeaf p H sp g depth I start start (leaf + 238 + 72) l cost s) :
    CheckedArrives p s fun u =>
      InLeaf p H sp g depth I start start (leaf + 320) l cost u ∧ u.regs 8 = sp + word 56 ∧
        u.regs 7 = sp + word 128 ∧ u.regs 6 = sp + word 56 + 32 ∧ u.mem = s.mem := by
  refine from_pc (h.pc.trans (by decide : leaf + 238 + 72 = leaf + 310)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_until text ex 320
  exact ⟨_, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl, congrArg (· + 56) h.stack,
    congrArg (· + 128) h.stack, congrArg (· + 88) h.stack, rfl⟩

/-- The function returns. -/
theorem leafLeave (code : Linked p I start (leaf, btcdRV64TapLeafHash))
    (h : InLeaf p H sp g depth I start start (leaf + 320 + 72) l cost s) (at_ : (0, 8, link) ∈ l)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => u.pc = link ∧ u.regs 2 = sp + 120 ∧ u.regs 27 = g ∧
      u.mem = s.mem := by
  refine from_pc (h.pc.trans (by decide : leaf + 320 + 72 = leaf + 392)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, even, trivial, h.thread, trivial⟩

end BtcLean.Impl.ISA.RV64.Taproot
