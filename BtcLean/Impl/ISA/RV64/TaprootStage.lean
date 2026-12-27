import BtcLean.Impl.ISA.RV64.TaprootReady
import BtcLean.Impl.ISA.TaprootSeat

/-!
  # The btcd BIP341 signature hash between two calls on RV64

  The function opens a frame of 192 bytes. Its register arguments go to the
  slots of the caller, which start eight bytes above the frame. Each call that
  uses the buffer gets one rule here. The rule asks for the argument registers
  and gives the state after the return.

  Checked claims:
  * Each rule extends the message by the bytes that the arguments select, and
    it keeps the known words of the frame.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize

/-- The state of a routine at one program counter. The routine may change the
parts `area` of its frame, and the buffer is at `o`. -/
structure StageIn (top : Nat) (area : List (Nat × Nat)) (p : Permissions) (H : GoHeap)
    (sp g : Word) (depth : Nat) (I : Word → Prop) (start : Memory) (o pc : Word) (l : Fields)
    (cost size : Nat) (msg : List UInt8) (s : State) : Prop where
  /-- The program counter. -/
  pc : s.pc = pc
  /-- The stack pointer. -/
  stack : s.regs 2 = sp
  /-- The goroutine. -/
  thread : s.regs 27 = g
  /-- The frame and the buffer. -/
  seat : Seat writerAssert p H ⟨sp, depth, top⟩ g I start area o l cost msg s.mem
  /-- A bound for the length of the message. -/
  short : msg.length ≤ size

/-- The state of the signature hash itself. -/
abbrev Stage := StageIn 280 area

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g o a b q w x src : Word}
  {depth e fee cost more size n k off i most : Nat} {I : Word → Prop} {start m : Memory}
  {l l' : Fields} {msg input : List UInt8} {s t u : State} {post : State → Prop} {v : Args}
  {top : Nat} {area : List (Nat × Nat)} {kind : UInt8} {outs : List TxOut}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension} {rs : List (Nat × Nat)}

/-- The function stores a word in its frame and continues with its code. -/
theorem keep {pc : Word} {r : Nat → Word} {code : Array (BitVec 8)} {base : Word}
    (h : Seat writerAssert p H ⟨sp, depth, top⟩ g I start area o l cost msg m)
    (linked : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid l [(off, k)] top)
    (fits : Within [(off, k)] area) (slot : Slot top (word off) k)
    (value : ∀ q, readLE (storeLE k q (sp + word off) w) (sp + word off) k = x)
    (run : ∀ q, Seat writerAssert p H ⟨sp, depth, top⟩ g I start area o ((off, k, x) :: l) cost
      msg q → Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post)
    (inner : off + k ≤ top := by decide) :
    DataAccess p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, storeLE k m (sp + word off) w⟩ post := by
  have next := h.save (w := w) off k avoid fits inner (value m)
  exact ⟨h.locals.frame.grant slot, run _ next (linked.now next.locals.frame)⟩

/-- An aligned word of the frame can be read. -/
theorem load (h : Seat writerAssert p H ⟨sp, depth, top⟩ g I start area o l cost msg m)
    (slot : Slot top w k) : DataAccess p.readable (sp + w) k := h.locals.frame.get slot

namespace StageIn

local notation "On" => StageIn top area p H sp g depth I start o

/-- An aligned word of the frame can be read. -/
theorem get (h : On a l cost size msg s) {q : Word}
    (slot : Slot top q k) : DataAccess p.readable (sp + q) k := h.seat.locals.frame.get slot

/-- A known word of the frame. -/
theorem know (h : On a l cost size msg s) (f : Nat × Nat × Word)
    (mem : f ∈ l) : readLE s.mem (sp + word f.1) f.2.1 = f.2.2 := h.seat.locals.holds f mem

/-- The stage needs only the memory and three registers. -/
theorem goto (h : On a l cost size msg s)
    (at_ : t.pc = b ∧ t.regs 2 = sp ∧ t.regs 27 = g) (same : t.mem = s.mem) :
    On b l cost size msg t :=
  ⟨at_.1, at_.2.1, at_.2.2, by rw [same]; exact h.seat, h.short⟩

/-- Some known words are no longer needed, and larger bounds are also bounds. -/
theorem relax (h : On a l cost size msg s) (sub : ∀ q ∈ l', q ∈ l)
    (le : cost ≤ more) (le' : size ≤ n) :
    On a l' more n msg s :=
  { h with
    seat := (h.seat.forget sub).weaken le
    short := h.short.trans le' }

/-- A trampoline keeps the stage and the argument registers. -/
theorem hop (h : On a l cost size msg s) (jump : Hops p I start a b)
    (next : ∀ t, On b l cost size msg t →
      (∀ k, k ≠ 31 → t.regs k = s.regs k) → t.mem = s.mem → Served p lib post t) :
    Served p lib post s := by
  refine .block (from_pc h.pc (jump s.mem s.regs h.seat.locals.frame.same)) fun t ⟨pc, regs, mem⟩ =>
    next t (h.goto ⟨pc, ?_, ?_⟩ mem) regs mem
  · exact (regs 2 (by decide)).trans h.stack
  exact (regs 27 (by decide)).trans h.thread

/-- The entry of a callee. -/
theorem enter {high : Nat} {code : Array (BitVec 8)}
    (h : On a l cost size msg s) (linked : Linked p I start (a, code))
    (deep : e ≤ depth) (fits : high ≤ top) (link : s.regs 1 = b) (even : b &&& ~~~1 = b) :
    GoEnter p H e high a code I start s where
  pc := h.pc
  loaded := linked.now h.seat.locals.frame
  even := by rw [link]; exact even
  frame := by
    rw [h.stack, h.thread]
    exact h.seat.locals.frame.enter deep fits

/-- The room that is left. -/
theorem room (h : On a l cost size msg s)
    (all : cost + fee ≤ H.room start) : fee ≤ H.room s.mem := by
  have := h.seat.locals.effect.grown.room
  omega

/-- The state after a call that appended to the buffer. -/
theorem back {ptr cap : Word} (h : On a l cost size msg s)
    (buffer : GoBuffer p H ⟨sp, depth, top⟩ I start o ptr cap msg s.mem) (ret : Back s t)
    (link : s.regs 1 = b) (reply : Appends p H o ptr cap (msg ++ input) s.mem t.mem)
    (effect : GoEffect p writerAssert H (s.regs 2) [(o, 40), (ptr, cap.toNat), (s.regs 2 + 8, n)]
      fee s.mem t.mem) (avoid : Avoid l [(8, n)] top) (within : Within [(8, n)] area)
    (fits : 8 + n ≤ top) (len : input.length ≤ k) :
    On b l (cost + fee) (size + k) (msg ++ input) t where
  pc := ret.1.trans link
  stack := ret.2.1.trans h.stack
  thread := ret.2.2.trans h.thread
  seat := by
    rw [h.stack] at effect
    refine h.seat.sent (rs := [(8, n)]) buffer effect reply avoid within ?_
    intro r mem
    obtain rfl := List.mem_singleton.mp mem
    dsimp only
    omega
  short := by
    have := h.short
    rw [List.length_append]
    omega

/-- The function appends one byte. -/
theorem byte (h : On btcdRV64BufferWriteByteTrampolineBase l cost size
      msg s) (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (link : s.regs 1 = b) (even : b &&& ~~~1 = b) (arg : s.regs 10 = o) {c : UInt8}
    (value : (s.regs 11).truncate 8 = c.toBitVec) (avoid : Avoid l [(8, 16)] top)
    (small : size + 1 ≤ most) (left : cost + fee ≤ H.room start)
    (next : ∀ t, t.regs 10 = 0 →
      On b l (cost + fee) (size + 1) (msg ++ [c]) t →
      Served p lib post t)
    (within : Within [(8, 16)] area := by decide) (high : 24 ≤ top := by decide) :
    Served p lib post s := by
  refine h.hop (hopByte env.texts) fun u hu regs mem => ?_
  have u10 := (regs 10 (by decide)).trans arg
  have u11 := regs 11 (by decide)
  have link := (regs 1 (by decide)).trans link
  obtain ⟨ptr, cap, buffer⟩ := hu.seat.buffer
  have enter := hu.enter (high := 24) (code := btcdRV64BufferWriteByte)
    (env.texts _ (by simp [texts])) env.deep high link even
  refine (env.buffer.byte I start ptr cap msg u (fun _ => id) (fun _ _ => rfl) enter ?_ ?_
    (hu.room left)).bind fun t ⟨ret, err, reply, effect⟩ => next t err ?_
  · rw [u10, hu.stack]
    exact (buffer.enter hu.seat.locals.frame env.deep high).held
  · have := hu.short
    omega
  rw [u10, u11] at reply
  rw [u10] at effect
  rw [show UInt8.ofBitVec (BitVec.truncate 8 (s.regs 11)) = c by rw [value]] at reply
  exact hu.back buffer ret link reply effect avoid within high (Nat.le_refl _)

/-- The function appends a slice. -/
theorem append (h : On btcdRV64BufferWriteBase l cost size
      msg s) (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (link : s.regs 1 = b) (even : b &&& ~~~1 = b) (arg : s.regs 10 = o) (at_ : s.regs 11 = src)
    (len : s.regs 12 = word input.length) (enough : input.length ≤ (s.regs 13).toNat)
    (source : Source p H ⟨sp, depth, top⟩ s.mem src input.length)
    (apart : ∀ ptr cap, GoBuffer p H ⟨sp, depth, top⟩ I start o ptr cap msg s.mem →
      Clear (GoBuffer.objects o ptr cap) src input.length)
    (bytes : ShaReply.argument s.mem src (word input.length) = input)
    (avoid : Avoid l [(8, 32)] top) (small : size + input.length ≤ most)
    (left : cost + fee ≤ H.room start)
    (next : ∀ t, t.regs 11 = 0 → On b l (cost + fee)
      (size + input.length) (msg ++ input) t → Served p lib post t)
    (within : Within [(8, 32)] area := by decide) (high : 40 ≤ top := by decide) :
    Served p lib post s := by
  obtain ⟨ptr, cap, buffer⟩ := h.seat.buffer
  have enter := h.enter (high := 40) (code := btcdRV64BufferWrite) (env.texts _ (by simp [texts]))
    env.deep high link even
  refine (env.buffer.write I start ptr cap msg input s (fun _ => id) (fun _ _ => rfl) enter ?_ ?_
    (h.room left) len enough ?_ ?_ (by rw [at_, len]; exact bytes)).bind
    fun t ⟨ret, err, reply, effect⟩ => next t err ?_
  · rw [arg, h.stack]
    exact (buffer.enter h.seat.locals.frame env.deep high).held
  · have := h.short
    omega
  · rw [h.stack, at_]
    exact source.enter h.seat.locals.frame env.deep high
  · rw [arg, at_]
    exact apart ptr cap buffer
  rw [arg] at reply effect
  exact h.back buffer ret link reply effect avoid within high (Nat.le_refl _)

/-- The function appends a slice through the trampoline of Write. -/
theorem write (h : On btcdRV64BufferWriteTrampolineBase l cost size
      msg s) (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (link : s.regs 1 = b) (even : b &&& ~~~1 = b) (arg : s.regs 10 = o) (at_ : s.regs 11 = src)
    (len : s.regs 12 = word input.length) (enough : input.length ≤ (s.regs 13).toNat)
    (source : Source p H ⟨sp, depth, top⟩ s.mem src input.length)
    (apart : ∀ ptr cap, GoBuffer p H ⟨sp, depth, top⟩ I start o ptr cap msg s.mem →
      Clear (GoBuffer.objects o ptr cap) src input.length)
    (bytes : ShaReply.argument s.mem src (word input.length) = input)
    (avoid : Avoid l [(8, 32)] top) (small : size + input.length ≤ most)
    (left : cost + fee ≤ H.room start)
    (next : ∀ t, t.regs 11 = 0 → On b l (cost + fee)
      (size + input.length) (msg ++ input) t → Served p lib post t)
    (within : Within [(8, 32)] area := by decide) (high : 40 ≤ top := by decide) :
    Served p lib post s := by
  refine h.hop (hopWrite env.texts) fun u hu regs mem => ?_
  rw [← mem] at source bytes apart
  exact hu.append env ((regs 1 (by decide)).trans link) even ((regs 10 (by decide)).trans arg)
    ((regs 11 (by decide)).trans at_) ((regs 12 (by decide)).trans len)
    (by rw [regs 13 (by decide)]; exact enough) source apart bytes avoid small left next within high

/-- The function asks for a new object, which misses the buffer. -/
theorem make (h : On btcdRV64NewObjectTrampolineBase l cost size
      msg s) (texts : ∀ t ∈ texts, Linked p I start t) (k : GoType)
    (type : Constant p I start (k.base, k.image)) (makes : GoType.Makes p lib H e)
    (deep : e ≤ depth) (link : s.regs 1 = b) (even : b &&& ~~~1 = b) (arg : s.regs 10 = k.base)
    (avoid : Avoid l [(8, 8)] top) (room : cost + H.charge k.size ≤ H.room start)
    (next : ∀ t x, t.regs 10 = x → GoLocals.Fresh p H ⟨sp, depth, top⟩ I start t.mem [(x, k.size)] →
      (∀ ptr cap, GoBuffer p H ⟨sp, depth, top⟩ I start o ptr cap msg t.mem →
        Clear (GoBuffer.objects o ptr cap) x k.size) →
      On b l (cost + H.charge k.size) size msg t →
      Served p lib post t)
    (within : Within [(8, 8)] area := by decide) (high : 16 ≤ top := by decide) :
    Served p lib post s := by
  obtain ⟨ptr, cap, buffer⟩ := h.seat.buffer
  have frame := h.seat.locals.frame
  have away : ∀ r ∈ [(8, 8)], r.1 + r.2 ≤ top := fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact high
  refine ReadyIn.make ⟨h.pc, h.stack, h.thread, h.seat.locals⟩ texts k type makes deep link even arg
    avoid room (fun t x t10 _ own free _ effect ht => next t x t10 own ?_ ?_) within high
  · have moved := buffer.after effect (buffer.head.parts (rs := [(8, 8)]) frame away)
      (buffer.data.parts (rs := [(8, 8)]) frame away)
    intro ptr' cap' other
    obtain ⟨rfl, rfl⟩ := moved.same other
    intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (buffer.head.miss free).flip
    exact (buffer.data.miss free).flip
  exact ⟨ht.pc, ht.stack, ht.thread, h.seat.step (rs := [(8, 8)]) effect avoid within away, h.short⟩

/-- The type of an integer that the function appends. -/
def Number (w : Word) : Prop := w = btcdRV64Uint32TypeBase ∨ w = btcdRV64Int32TypeBase

/-- The function appends an integer that it stored in its frame. -/
theorem number (h : On btcdRV64BinaryWriteTrampolineBase
      ((off, 4, x) :: l) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (link : s.regs 1 = b) (even : b &&& ~~~1 = b) (table : s.regs 10 = btcdRV64WriterITabBase)
    (arg : s.regs 11 = o)
    (order : s.regs 12 = btcdRV64LittleEndianITabBase ∧ s.regs 13 = btcdRV64ZeroBase)
    (type : Number (s.regs 14)) (at_ : s.regs 15 = sp + word off) {c : UInt32}
    (value : x.truncate 32 = c.toBitVec) (avoid : Avoid l [(8, 48)] top)
    (place : 56 ≤ off ∧ off + 4 ≤ top ∧ off % 4 = 0)
    (small : size + 4 ≤ most) (left : cost + fee ≤ H.room start)
    (next : ∀ t, t.regs 10 = 0 → On b l (cost + fee) (size + 4)
      (msg ++ Codec.encode c) t → Served p lib post t)
    (within : Within [(8, 48)] area := by decide) (high : 56 ≤ top := by decide) :
    Served p lib post s := by
  refine h.hop (hopNumber env.texts) fun u hu regs mem => ?_
  have u10 := (regs 10 (by decide)).trans table
  have u11 := (regs 11 (by decide)).trans arg
  have u12 := (regs 12 (by decide)).trans order.1
  have u13 := (regs 13 (by decide)).trans order.2
  have u14 := regs 14 (by decide)
  have u15 := (regs 15 (by decide)).trans at_
  have link := (regs 1 (by decide)).trans link
  have frame := hu.seat.locals.frame
  have held : ShaReply.argument u.mem (sp + word off) 4 = Codec.encode c := by
    refine SerializerWord.read32 ?_
    rw [hu.know (off, 4, x) (.head _)]
    exact value
  obtain ⟨ptr, cap, buffer⟩ := hu.seat.buffer
  have const (t : Word × Array (BitVec 8)) (one : t ∈ constants) : Mapped t.1 t.2 u.mem :=
    (env.constants t one).now frame
  have enter := hu.enter (high := 56) (code := btcdRV64BinaryWrite) (env.texts _ (by simp [texts]))
    env.deep high link even
  refine (env.writers.number I start ptr cap msg u (fun _ => id) (fun _ _ => rfl) enter u10
    (const (btcdRV64WriterITabBase, btcdRV64WriterITab) (by simp [constants])) ?_ u12
    (const (btcdRV64LittleEndianITabBase, btcdRV64LittleEndianITab) (by simp [constants])) u13
    ?_ ?_ (hu.room left) ?_ ?_ ?_).bind fun t ⟨ret, err, reply, effect⟩ => next t err ?_
  · rw [u11, hu.stack]
    exact (buffer.enter frame env.deep high).held
  · rw [u14]
    exact type.imp
      (⟨·, const (btcdRV64Uint32TypeBase, btcdRV64Uint32Type) (by simp [constants])⟩)
      (⟨·, const (btcdRV64Int32TypeBase, btcdRV64Int32Type) (by simp [constants])⟩)
  · have := hu.short
    omega
  · have align := frame.aligned
    rw [u15, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    dsimp only at align
    omega
  · rw [hu.stack, u15]
    exact .slot frame env.deep place.1 place.2.1
  · rw [u11, u15]
    intro r one
    exact (((buffer.fresh r one).1).frame frame (off := off) (l := 4) place.2.1).flip
  rw [u11, u15, held] at reply
  rw [u11] at effect
  exact (hu.relax (l' := l) (fun _ => .tail _) (Nat.le_refl _) (Nat.le_refl _)).back buffer ret
    link reply effect avoid within high (Nat.le_refl _)

end StageIn

end BtcLean.Impl.ISA.RV64.Taproot
