import BtcLean.Impl.ISA.FrameQuad
import BtcLean.Impl.ISA.GoDeeper
import BtcLean.Impl.ISA.RV64.AmountRuns
import BtcLean.Impl.ISA.RV64.BufferRuns
import BtcLean.Impl.ISA.RV64.FrameStage
import BtcLean.Impl.ISA.RV64.GoType
import BtcLean.Impl.ISA.RV64.JoinWindow
import BtcLean.Impl.ISA.RV64.LoopFrame
import BtcLean.Impl.ISA.RV64.ReadyCall
import BtcLean.Impl.ISA.RV64.SegwitNested
import BtcLean.Impl.ISA.RV64.ShaCalls
import BtcLean.Impl.ISA.RV64.SigHashesTx
import BtcLean.Impl.ISA.RV64.TaprootStage
import BtcLean.Impl.ISA.RV64.WriteRuns
import BtcLean.Impl.ISA.SigHashesElems

/-!
  # The parts of the program that btcd's newTxSigHashes uses on RV64

  btcd's newTxSigHashes calls five functions that hash parts of a transaction.
  Each writes the parts to a buffer and passes the bytes to Sum256. This module
  lists the linked code, the constants, the facts about the writers and the
  library contracts that they use.
  It also joins the last blocks of the five functions, which copy the hash from
  the result area of Sum256 to the frame and from there to the caller.

  Checked claims:
  * The parts stay valid for a callee with more inputs.
  * After the two copies the result area of the caller holds the hash.
-/

namespace BtcLean.Impl.ISA.RV64.SigHashes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves every allocation of one type for which there is room. -/
def Allocates (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat)
    (type : Word × Array (BitVec 8)) (size : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 16 btcdRV64NewObjectBase btcdRV64NewObject I start s →
    s.regs 10 = type.1 → Mapped type.1 type.2 s.mem → Span p.readable type.1 type.2.size →
    H.charge size ≤ H.room s.mem → Answers lib s (GoType.Made p H size s)

/-- The buffer type with its descriptor. -/
abbrev bufferType : Word × Array (BitVec 8) := (GoType.buffer.base, GoType.buffer.image)

/-- The code that the five functions run or enter. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64HashOutputsBase, btcdRV64HashOutputs),
    (btcdRV64HashPrevOutsBase, btcdRV64HashPrevOuts),
    (btcdRV64HashSequenceBase, btcdRV64HashSequence),
    (btcdRV64HashInputAmountsBase, btcdRV64HashInputAmounts),
    (btcdRV64HashInputScriptsBase, btcdRV64HashInputScripts),
    (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline),
    (btcdRV64NewObjectBase, btcdRV64NewObject),
    (btcdRV64WriteTxOutBase, btcdRV64WriteTxOut),
    (btcdRV64WriteVarBytesBase, btcdRV64WriteVarBytes),
    (btcdRV64BufferWriteTrampolineBase, btcdRV64BufferWriteTrampoline),
    (btcdRV64BufferWriteBase, btcdRV64BufferWrite),
    (btcdRV64BinaryWriteTrampolineBase, btcdRV64BinaryWriteTrampoline),
    (btcdRV64BinaryWriteBase, btcdRV64BinaryWrite),
    (btcdRV64Sha256TrampolineBase, btcdRV64Sha256Trampoline),
    (btcdRV64Sha256Base, btcdRV64Sha256)]

/-- The constants that they or their callees read. -/
def constants : List (Word × Array (BitVec 8)) :=
  [bufferType, (btcdRV64WriterITabBase, btcdRV64WriterITab)]

/-- The code, the constants and the services. Each call may use `e` bytes of
stack and takes at most `fee` from the heap. A message has at most `most`
bytes. -/
structure Tools (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop) (start : Memory)
    (e fee most : Nat) : Prop where
  /-- The code. -/
  texts : ∀ t ∈ texts, Linked p I start t
  /-- The constants. -/
  constants : ∀ t ∈ constants, Constant p I start t
  /-- The allocator makes buffers. -/
  makes : Allocates p lib H e bufferType 40
  /-- The wire writers append their arguments. -/
  writers : BufferRuns p lib H e most fee I start
  /-- The method Write of the buffer appends its argument. -/
  sums : WriteRuns p lib H e most fee I start
  /-- binary.Write appends an amount. -/
  amounts : AmountRuns p lib H e most fee I start
  /-- Sum256 serves its calls. -/
  sha : ShaCalls p lib H e fee
  /-- SHA-256 can hash every such message. -/
  short : most < 2 ^ 61

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g a b : Word} {A : StackArea}
  {depth e fee cost most k n top : Nat} {I J : Word → Prop} {start first m : Memory} {s : State}
  {l : Fields} {area : List (Nat × Nat)} {post : State → Prop}

/-- The parts serve a callee with more inputs. -/
theorem Tools.widen (h : Tools p lib H I start e fee most) (f : GoFrame p H A g I start m) :
    Tools p lib H (fun x => I x ∨ J x) m e fee most :=
  { h with
    texts := fun t mem => (h.texts t mem).widen f
    constants := fun t mem => (h.constants t mem).widen f
    writers := h.writers.widen (fun _ => .inl) f.same
    sums := h.sums.widen (fun _ => .inl) f.same
    amounts := h.amounts.widen (fun _ => .inl) f.same }

/-- The parts stay valid while the inputs do. -/
theorem Tools.now (h : Tools p lib H I start e fee most) (f : GoFrame p H A g I start m) :
    Tools p lib H I m e fee most := by
  have := h.widen (J := fun _ => False) f
  rwa [show (fun x => I x ∨ False) = I from funext fun x => or_false _] at this

/-- Run the two instructions of a linked trampoline. -/
local macro "sum_hop " code:ident : tactic =>
  `(tactic|
    (intro m r same
     have text := fun i hi => (same _ (($code).2.1.2 i hi)).trans (($code).2.2 i hi)
     have ex := ($code).1
     dsimp only at text ex
     change Text.Mapped _ _ m at text
     rv_block text
     exact ⟨_, .refl, by dsimp only; decide, fun k ne => by simp [put_apply, ne], rfl⟩))

/-- The trampoline to the allocator. -/
theorem hopNew
    (code : Linked p I start (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline)) :
    Hops p I start btcdRV64NewObjectTrampolineBase btcdRV64NewObjectBase := by
  sum_hop code

/-- The trampoline to the buffer's Write. -/
theorem hopAppend
    (code : Linked p I start (btcdRV64BufferWriteTrampolineBase, btcdRV64BufferWriteTrampoline)) :
    Hops p I start btcdRV64BufferWriteTrampolineBase btcdRV64BufferWriteBase := by
  sum_hop code

/-- The trampoline to binary.Write. -/
theorem hopAmount
    (code : Linked p I start (btcdRV64BinaryWriteTrampolineBase, btcdRV64BinaryWriteTrampoline)) :
    Hops p I start btcdRV64BinaryWriteTrampolineBase btcdRV64BinaryWriteBase := by
  sum_hop code

/-- The trampoline to Sum256. -/
theorem hopSum256
    (code : Linked p I start (btcdRV64Sha256TrampolineBase, btcdRV64Sha256Trampoline)) :
    Hops p I start btcdRV64Sha256TrampolineBase btcdRV64Sha256Base := by
  sum_hop code

/-- A trampoline keeps the frame, the memory and the argument registers. -/
theorem jump (h : ReadyIn top area p H sp g depth I start first a l cost s)
    (hops : Hops p I start a b)
    (next : ∀ t, ReadyIn top area p H sp g depth I start first b l cost t →
      (∀ k, k ≠ 31 → t.regs k = s.regs k) → t.mem = s.mem → Served p lib post t) :
    Served p lib post s := by
  refine .block (from_pc h.pc (hops s.mem s.regs h.locals.frame.same)) fun t ⟨pc, regs, mem⟩ =>
    next t (h.goto ⟨pc, ?_, ?_⟩ mem) regs mem
  · exact (regs 2 (by decide)).trans h.stack
  exact (regs 27 (by decide)).trans h.thread

/-- The function asks for a new object of one type. -/
theorem allocate {type : Word × Array (BitVec 8)}
    (h : ReadyIn top area p H sp g depth I start first btcdRV64NewObjectTrampolineBase l cost s)
    (hops : Linked p I start (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline))
    (object : Linked p I start (btcdRV64NewObjectBase, btcdRV64NewObject))
    (held : Constant p I start type) (makes : Allocates p lib H e type n)
    (deep : e ≤ depth) (link : s.regs 1 = b) (even : b &&& ~~~1 = b) (arg : s.regs 10 = type.1)
    (avoid : Avoid l [(8, 8)] top) (room : cost + H.charge n ≤ H.room first)
    (next : ∀ t o, t.regs 10 = o → (n % 8 = 0 → o.toNat % 8 = 0) →
      GoLocals.Fresh p H ⟨sp, depth, top⟩ I first t.mem [(o, n)] →
      (∀ i, i < n → ¬H.live s.mem (o + word i)) → (∀ i, i < n → t.mem (o + word i) = 0) →
      GoEffect p writerAssert H sp [(sp + 8, 8)] (H.charge n) s.mem t.mem →
      ReadyIn top area p H sp g depth I start first b l (cost + H.charge n) t →
      Served p lib post t)
    (within : Within [(8, 8)] area := by decide) (high : 16 ≤ top := by decide) :
    Served p lib post s := by
  refine jump h (hopNew hops) fun u hu regs um => ?_
  have frame := hu.locals.frame
  have grown := hu.locals.effect.grown
  have u1 := (regs 1 (by decide)).trans link
  refine (makes I start u (hu.enter object u1 even deep high) ((regs 10 (by decide)).trans arg)
    (held.now frame) held.1 (by have := grown.room; omega)).run
    fun t ⟨ret, align, read, write, free, live, zero, effect⟩ => ?_
  have hu' := hu.reply u1 ret effect avoid within high
  rw [hu.stack, um] at effect
  rw [um] at free
  refine next t _ rfl align (fun r mem => ?_) free zero effect hu'
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨.fresh frame read write (by rw [um]; exact free) live,
    fun i hi was => free i hi (um ▸ grown.live _ was)⟩

/-- The function passes a slice to Sum256. The hash is eight bytes above its
stack pointer. -/
theorem digest {src : Word} {input : List UInt8}
    (h : ReadyIn top area p H sp g depth I start first btcdRV64Sha256TrampolineBase l cost s)
    (tools : Tools p lib H I start e fee most) (deep : e ≤ depth) (link : s.regs 1 = b)
    (even : b &&& ~~~1 = b) (at_ : s.regs 10 = src) (len : s.regs 11 = word input.length)
    (enough : input.length ≤ (s.regs 12).toNat) (legal : (s.regs 12).toNat < 2 ^ 63)
    (small : input.length ≤ most)
    (source : Source p H ⟨sp, depth, top⟩ s.mem src input.length)
    (bytes : ShaReply.argument s.mem src (word input.length) = input)
    (avoid : Avoid l [(8, 56)] top)
    (next : ∀ t, ShaReply.argument t.mem (sp + word 8) 32 = Sha256.sha256 input →
      GoEffect p writerAssert H sp [(sp + 8, 56)] 0 s.mem t.mem →
      ReadyIn top area p H sp g depth I start first b l cost t → Served p lib post t)
    (within : Within [(8, 56)] area := by decide) (high : 64 ≤ top := by decide) :
    Served p lib post s := by
  refine jump h (hopSum256 (tools.texts _ (by simp [SigHashes.texts]))) fun u hu regs um => ?_
  have frame := hu.locals.frame
  have u1 := (regs 1 (by decide)).trans link
  have u10 := (regs 10 (by decide)).trans at_
  have u11 := (regs 11 (by decide)).trans len
  refine (tools.sha.single I start input u
    (hu.enter (tools.texts (_, btcdRV64Sha256) (by simp [SigHashes.texts])) u1 even deep high)
    (small.trans_lt tools.short) u11 (by rw [regs 12 (by decide)]; exact enough)
    (by rw [regs 12 (by decide)]; exact legal)
    (by rw [u10, hu.stack, um]; exact source.enter h.locals.frame deep high)
    (by rw [u10, u11, um]; exact bytes)).run fun t ⟨back, hash, effect⟩ => ?_
  have ht := hu.reply u1 back effect avoid within high
  rw [hu.stack] at hash
  rw [hu.stack, um] at effect
  exact next t hash effect ht

/-- A part of a linked routine is a linked routine. The comparison drops the
bytes before the part only once, so it is fast for a long routine. -/
theorem Linked.slice {base : Word} {code sub : Array (BitVec 8)}
    (h : Linked p I start (base, code)) (off : Nat)
    (same : (code.toList.drop off).take sub.size = sub.toList) (even : off % 2 = 0 := by decide)
    (fits : off + sub.size ≤ code.size := by decide) :
    Linked p I start (base + word off, sub) := by
  refine h.part off even fits fun i lt => ?_
  have byte := congrArg (·[i]?) same
  simp only [List.getElem?_take_of_lt lt, List.getElem?_drop, Array.getElem?_toList] at byte
  rw [getElem!_def, getElem!_def, byte]

/-- A word of the buffer's header can be read. -/
theorem header {o ptr cap : Word} {msg : List UInt8} (h : GoBuffer p H A I first o ptr cap msg m)
    (off : Nat) (fits : off + 8 ≤ 40) (even : off % 8 = 0) :
    DataAccess p.readable (o + word off) 8 :=
  ⟨lined_word h.aligned even, h.head.read.field off 8 fits⟩

/-- The bytes of a buffer are a slice for a callee. -/
theorem contents {o ptr cap : Word} {msg : List UInt8}
    (h : GoBuffer p H A I first o ptr cap msg m) :
    Source p H A m ptr msg.length := by
  have fits := h.holds.fits
  have cut {P : Word → Prop} (h : Span P ptr cap.toNat) : Span P ptr msg.length :=
    ⟨by have := h.1; omega, fun i hi => h.2 i (by omega)⟩
  exact ⟨cut h.data.read, cut h.data.safe, cut h.data.off⟩

/-- The offset of a row of eight bytes. -/
theorem eightfold (k : Nat) : word k <<< 3 = word (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

/-- The next row of eight bytes. -/
theorem nextRow (a : Word) (k : Nat) : a + word (8 * k) + 8 = a + word (8 * (k + 1)) := by
  rw [BitVec.add_assoc]
  exact congrArg (a + ·) (BitVec.ofNat_add (8 * k) 8).symm

/-- The signed test of a loop counter. -/
theorem counter {c : Word} (few : c.toNat < 2 ^ 63) (le : k ≤ c.toNat) :
    (word k).toInt < c.toInt ↔ k < c.toNat := by
  have wk : (word k).toNat = k := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)]
  omega

/-- A word of the table of a slice of pointers. -/
theorem cell {t : Word} {c : Nat} (span : Span (fun x => p.readable x ∧ I x) t (8 * c))
    (align : t.toNat % 8 = 0) (f : GoFrame p H A g I start m) (lt : k < c) :
    DataAccess p.readable (t + word (8 * k)) 8 ∧
      readLE m (t + word (8 * k)) 8 = readLE start (t + word (8 * k)) 8 := by
  have part := span.field (8 * k) 8 (by omega)
  exact ⟨⟨lined_word align (by omega), part.mono fun _ h => h.1⟩,
    f.read (part.mono fun _ h => h.2)⟩

/-- The block from `a` to `b` prepares a copy of 32 bytes from the offset `i`
of the frame to the offset `o`. -/
def Steers (p : Permissions) (base : Word) (code : Array (BitVec 8)) (a b : Word) (i o : Nat) :
    Prop :=
  TextAccess p base code.size → ∀ (r : Nat → Word) (m : Memory), Mapped base code m →
    CheckedArrives p ⟨a, r, m⟩ fun u => (u.pc = b ∧ u.regs 2 = r 2 ∧ u.regs 27 = r 27) ∧
      u.regs 8 = r 2 + word i ∧ u.regs 7 = r 2 + word o ∧ u.regs 6 = r 2 + word i + 32 ∧ u.mem = m

/-- The block at `a` loads the link, removes a frame of `n` bytes and returns. -/
def Leaves (p : Permissions) (base : Word) (code : Array (BitVec 8)) (a : Word) (n : Nat) : Prop :=
  TextAccess p base code.size → ∀ (r : Nat → Word) (m : Memory), Mapped base code m →
    DataAccess p.readable (r 2) 8 → readLE m (r 2) 8 &&& ~~~1 = readLE m (r 2) 8 →
    CheckedArrives p ⟨a, r, m⟩ fun u => u.pc = readLE m (r 2) 8 ∧ u.regs 2 = r 2 + word n ∧
      u.regs 27 = r 27 ∧ u.mem = m

/-- Run a block that prepares a copy and ends at the given offset. -/
macro "steer " stop:num : tactic =>
  `(tactic|
    (intro ex r m text
     rv_until text ex $stop
     exact ⟨_, .refl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩))

/-- Run the epilogue. -/
macro "leave" : tactic =>
  `(tactic|
    (intro ex r m text get even
     rv_window text ex
     exact ⟨get, even, rfl, trivial⟩))

/-- A function that has the hash eight bytes above its stack pointer copies it
to its frame and to the result area, and returns. -/
theorem copyHash {base link a1 b1 a2 b2 a3 : Word} {code : Array (BitVec 8)} {i o k : Nat}
    (h : ReadyIn top area p H sp g depth I start first a1 [(0, 8, link)] cost s)
    (linked : Linked p I start (base, code)) (even : link &&& ~~~1 = link)
    (one : Steers p base code a1 b1 8 i) (first_ : Linked p I start (b1, ByteLoop.fromLocal))
    (two : Steers p base code a2 b2 i o) (second : Linked p I start (b2, ByteLoop.fromLocal))
    (three : Leaves p base code a3 k)
    (joins : b1 + 72 = a2 ∧ b2 + 72 = a3 := by decide)
    (gaps : 40 ≤ i ∧ i + 32 ≤ o ∧ o + 32 ≤ top := by decide)
    (within : Within [(i, 32)] area ∧ Within [(o, 32)] area := by decide) :
    CheckedArrives p s fun u => u.pc = link ∧ u.regs 2 = sp + word k ∧ u.regs 27 = g ∧
      ShaReply.argument u.mem (sp + word o) 32 = ShaReply.argument s.mem (sp + word 8) 32 ∧
      GoLocals writerAssert p H ⟨sp, depth, top⟩ g I start first area [] cost u.mem := by
  refine CheckedArrives.next (from_pc h.pc (one linked.1 s.regs s.mem
    (linked.now h.locals.frame))) fun t ⟨at_, t8, t7, t6, tm⟩ => ?_
  rw [h.stack] at t8 t7 t6
  have ht := h.goto ⟨at_.1, at_.2.1.trans h.stack, at_.2.2.trans h.thread⟩ tm
  have away (off : Nat) (low : 40 ≤ off) (fits : off + 32 ≤ top) :
      Avoid [(0, 8, link)] [(off, 32)] top := fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨by dsimp only; omega, fun r one => ?_⟩
    obtain rfl := List.mem_singleton.mp one
    dsimp only
    omega
  refine (ht.moved first_ ByteLoop.roundLocal t8 t7 t6 (.inr (by omega)) (by omega)
    (away i gaps.1 (by omega)) within.1 (by omega)).next fun u ⟨hu, _, _⟩ => ?_
  have hu := hu.forget (l' := quad i (words t.mem (sp + word 8)) ++ [(0, 8, link)]) fun _ h => h
  refine CheckedArrives.next (from_pc (hu.pc.trans joins.1) (two linked.1 u.regs u.mem
    (linked.now hu.locals.frame))) fun v ⟨at_, v8, v7, v6, vm⟩ => ?_
  rw [hu.stack] at v8 v7 v6
  have hv := hu.goto ⟨at_.1, at_.2.1.trans hu.stack, at_.2.2.trans hu.thread⟩ vm
  refine ((hv.forget (l' := [(0, 8, link)]) fun _ h => List.mem_append_right _ h).moved second
    ByteLoop.roundLocal v8 v7 v6 (.inr (by omega)) (by omega) (away o (by omega) (by omega))
    within.2 (by omega)).next fun w ⟨hw, same, _⟩ => ?_
  obtain ⟨get, cell⟩ := hw.linkGet (List.mem_append_right _ (.head _)) (by omega)
  refine CheckedArrives.next (from_pc (hw.pc.trans joins.2) (three linked.1 w.regs w.mem
    (linked.now hw.locals.frame) (by rw [hw.stack]; exact get)
    (by rw [hw.stack, cell]; exact even))) fun x ⟨pc, x2, x27, xm⟩ => ?_
  rw [hw.stack] at pc x2
  refine ⟨x, .refl, pc.trans cell, x2, x27.trans hw.thread, ?_, by
    rw [xm]; exact hw.locals.forget (List.forall_mem_nil _)⟩
  rw [xm]
  refine same.trans (argument_words fun i hi => ?_)
  refine (quad_words (fun f mem => hv.locals.holds f (List.mem_append_left _ mem)) i hi).trans ?_
  rw [tm]

end BtcLean.Impl.ISA.RV64.SigHashes
