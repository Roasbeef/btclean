import BtcLean.Impl.ISA.X86.TaprootReady
import BtcLean.Impl.ISA.TaprootSeat

/-!
  # The btcd BIP341 signature hash between two calls on x86-64

  The function opens a frame of 184 bytes. Its register arguments go to the
  slots of the caller, which start 32 bytes above the frame. Each call that
  uses the buffer gets one rule here. The rule asks for the argument registers
  and gives the state after the return.

  Checked claims:
  * Each rule extends the message by the bytes that the arguments select, and
    it keeps the known words of the frame.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize

/-- The state of a routine with the control state `c`, which is a program
counter or a call. The routine may change the parts `area` of its frame, and
the buffer is at `o`. -/
structure StageIn (top : Nat) (area : List (Nat × Nat)) (p : Permissions) (H : GoHeap)
    (sp g : Word) (depth : Nat) (I : Word → Prop) (start : Memory) (o : Word)
    (c : State → Prop) (l : Fields) (cost size : Nat) (msg : List UInt8) (s : State) : Prop where
  /-- The control state. -/
  run : c s
  /-- The frame and the buffer. -/
  seat : Seat writerAssert p H ⟨sp, depth, top⟩ g I start area o l cost msg s.mem
  /-- A bound for the length of the message. -/
  short : msg.length ≤ size

/-- The state of the signature hash itself. -/
abbrev Stage := StageIn 272 area

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g o a b q w x src : Word}
  {depth e fee cost more size n k off i most : Nat} {I : Word → Prop} {start m : Memory}
  {l l' : Fields} {msg input : List UInt8} {s t u : State} {post : State → Prop} {v : Args}
  {top : Nat} {area : List (Nat × Nat)} {kind : UInt8} {outs : List TxOut}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension} {rs : List (Nat × Nat)}
  {c d : State → Prop}

/-- The function stores a word in its frame and continues with its code. -/
theorem keep {pc fs : Word} {r : Nat → Word} {f : Flags} {code : Array (BitVec 8)} {base : Word}
    (user : Canonical p)
    (h : Seat writerAssert p H ⟨sp, depth, top⟩ g I start area o l cost msg m)
    (linked : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid l [(off, k)] top)
    (fits : Within [(off, k)] area)
    (value : ∀ q, readLE (storeLE k q (sp + word off) w) (sp + word off) k = x)
    (run : ∀ q, Seat writerAssert p H ⟨sp, depth, top⟩ g I start area o ((off, k, x) :: l) cost
      msg q → Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post)
    (inner : off + k ≤ top := by decide) :
    UserSpan p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, f, storeLE k m (sp + word off) w, fs⟩ post := by
  have next := h.save (w := w) off k avoid fits inner (value m)
  exact ⟨user.write (h.locals.frame.held.high h.locals.frame.held.write inner), run _ next
    (linked.now next.locals.frame)⟩

/-- A word of the frame can be read. -/
theorem load (user : Canonical p)
    (h : Seat writerAssert p H ⟨sp, depth, top⟩ g I start area o l cost msg m)
    (fits : w.toNat + k ≤ top) : UserSpan p.readable (sp + w) k := view user h.locals.frame fits

/-- The control state after a CALL that ends a block. The argument states the
registers before the block. -/
macro "enters% " run:term : term =>
  `(⟨⟨by dsimp only; decide, rfl, ($run).thread, ($run).low, ($run).high⟩,
    congrArg (storeLE _ _ _) (by decide)⟩)

/-- The stage after a CALL. -/
theorem asks (h : Seat writerAssert p H ⟨sp, depth, top⟩ g I start area o l cost msg m)
    (deep : 8 ≤ depth) (short : msg.length ≤ size) (at_ : Enters a b sp g m t)
    (canonical : b.toNat < 2 ^ 47) :
    StageIn top area p H sp g depth I start o (Calls a b sp g) l cost size msg t := by
  refine ⟨.of at_ canonical, ?_, short⟩
  rw [at_.2]
  exact h.step (rs := []) (more := 0) (pushed h.locals.frame deep)
    (fun q mem => ⟨h.locals.inside q mem, fun _ no => by cases no⟩)
    (fun _ no => by cases no) fun _ no => by cases no

namespace StageIn

local notation "On" => StageIn top area p H sp g depth I start o

/-- A word of the frame can be read. -/
theorem get (h : On c l cost size msg s) (user : Canonical p) {q : Word}
    (fits : q.toNat + k ≤ top) : UserSpan p.readable (sp + q) k :=
  view user h.seat.locals.frame fits

/-- A known word of the frame. -/
theorem know (h : On c l cost size msg s) (f : Nat × Nat × Word)
    (mem : f ∈ l) : readLE s.mem (sp + word f.1) f.2.1 = f.2.2 := h.seat.locals.holds f mem

/-- The stage needs only the memory and the control state. -/
theorem goto (h : On c l cost size msg s) (at_ : d t) (same : t.mem = s.mem) :
    On d l cost size msg t := ⟨at_, by rw [same]; exact h.seat, h.short⟩

/-- Some known words are no longer needed, and larger bounds are also bounds. -/
theorem relax (h : On c l cost size msg s) (sub : ∀ q ∈ l', q ∈ l)
    (le : cost ≤ more) (le' : size ≤ n) :
    On c l' more n msg s :=
  { h with
    seat := (h.seat.forget sub).weaken le
    short := h.short.trans le' }

/-- The room that is left. -/
theorem room (h : On c l cost size msg s)
    (all : cost + fee ≤ H.room start) : fee ≤ H.room s.mem := by
  have := h.seat.locals.effect.grown.room
  omega

/-- The state after a call that appended to the buffer. -/
theorem back {ptr cap : Word} (h : On (Calls a b sp g) l cost size msg s) (deep : 8 ≤ depth)
    (buffer : GoBuffer p H ⟨sp, depth, top⟩ I start o ptr cap msg s.mem) (ret : Back s t)
    (reply : Appends p H o ptr cap (msg ++ input) s.mem t.mem)
    (effect : GoEffect p writerAssert H (s.regs 4) [(o, 40), (ptr, cap.toNat), (s.regs 4 + 8, n)]
      fee s.mem t.mem) (avoid : Avoid l [(0, n)] top) (within : Within [(0, n)] area)
    (fits : n ≤ top) (len : input.length ≤ k) :
    On (Runs b sp g) l (cost + fee) (size + k) (msg ++ input) t where
  run := h.run.back ret
  seat := by
    have effect := h.run.effect (qs := [(o, 40), (ptr, cap.toNat)]) h.seat.locals.frame deep effect
    refine h.seat.sent (rs := [(0, n)]) buffer effect reply avoid within ?_
    intro r mem
    obtain rfl := List.mem_singleton.mp mem
    dsimp only
    omega
  short := by
    have := h.short
    rw [List.length_append]
    omega

/-- The function appends one byte. -/
theorem byte (h : On (Calls btcdAMD64BufferWriteByteBase b sp g) l cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (arg : s.regs 0 = o) {c : UInt8}
    (value : (s.regs 3).truncate 8 = c.toBitVec) (avoid : Avoid l [(0, 16)] top)
    (small : size + 1 ≤ most) (left : cost + fee ≤ H.room start)
    (next : ∀ t, t.regs 0 = 0 → On (Runs b sp g) l (cost + fee) (size + 1) (msg ++ [c]) t →
      Served p lib post t)
    (within : Within [(0, 16)] area := by decide) (high : 16 ≤ top := by decide) :
    Served p lib post s := by
  have frame := h.seat.locals.frame
  have deep := env.deep
  obtain ⟨ptr, cap, buffer⟩ := h.seat.buffer
  refine (env.buffer.byte I start ptr cap msg s (fun _ mem => mem) (fun _ _ => rfl) (h.run.enter
      frame (env.texts (_, btcdAMD64BufferWriteByte) (by simp [texts])) deep (by omega)) ?_ ?_
      (h.room left)).bind fun t ⟨ret, err, reply, effect⟩ => next t err ?_
  · rw [arg]
    exact (h.run.buffer frame deep (by omega) buffer).held
  · have := h.short
    omega
  rw [arg, show UInt8.ofBitVec (BitVec.truncate 8 (s.regs 3)) = c by rw [value]] at reply
  rw [arg] at effect
  exact h.back (by omega) buffer ret reply effect avoid within high (Nat.le_refl _)

/-- The function appends a slice. -/
theorem write (h : On (Calls btcdAMD64BufferWriteBase b sp g) l cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (arg : s.regs 0 = o) (at_ : s.regs 3 = src)
    (len : s.regs 1 = word input.length) (enough : input.length ≤ (s.regs 7).toNat)
    (source : Source p H ⟨sp, depth, top⟩ s.mem src input.length)
    (apart : ∀ ptr cap, GoBuffer p H ⟨sp, depth, top⟩ I start o ptr cap msg s.mem →
      Clear (GoBuffer.objects o ptr cap) src input.length)
    (bytes : ShaReply.argument s.mem src (word input.length) = input)
    (avoid : Avoid l [(0, 32)] top) (small : size + input.length ≤ most)
    (left : cost + fee ≤ H.room start)
    (next : ∀ t, t.regs 3 = 0 → On (Runs b sp g) l (cost + fee)
      (size + input.length) (msg ++ input) t → Served p lib post t)
    (within : Within [(0, 32)] area := by decide) (high : 32 ≤ top := by decide) :
    Served p lib post s := by
  have frame := h.seat.locals.frame
  have deep := env.deep
  obtain ⟨ptr, cap, buffer⟩ := h.seat.buffer
  refine (env.buffer.write I start ptr cap msg input s (fun _ mem => mem) (fun _ _ => rfl)
      (h.run.enter frame (env.texts (_, btcdAMD64BufferWrite) (by simp [texts])) deep (by omega))
      ?_ ?_ (h.room left) len enough ?_ ?_ (by rw [at_, len]; exact bytes)).bind
    fun t ⟨ret, err, reply, effect⟩ => next t err ?_
  · rw [arg]
    exact (h.run.buffer frame deep (by omega) buffer).held
  · have := h.short
    omega
  · rw [at_]
    exact h.run.source frame deep (by omega) source
  · rw [arg, at_]
    exact apart ptr cap buffer
  rw [arg] at reply effect
  exact h.back (by omega) buffer ret reply effect avoid within high (Nat.le_refl _)

/-- The function asks for a new object, which misses the buffer. -/
theorem make (h : On (Calls btcdAMD64NewObjectBase b sp g) l cost size msg s)
    (texts : ∀ t ∈ texts, Linked p I start t) (k : GoType)
    (type : Constant p I start (k.base, k.image)) (makes : GoType.Makes p lib H e)
    (deep : 8 + e ≤ depth) (arg : s.regs 0 = k.base)
    (avoid : Avoid l [(0, 8)] top) (room : cost + H.charge k.size ≤ H.room start)
    (next : ∀ t x, t.regs 0 = x → GoLocals.Fresh p H ⟨sp, depth, top⟩ I start t.mem [(x, k.size)] →
      (∀ ptr cap, GoBuffer p H ⟨sp, depth, top⟩ I start o ptr cap msg t.mem →
        Clear (GoBuffer.objects o ptr cap) x k.size) →
      On (Runs b sp g) l (cost + H.charge k.size) size msg t →
      Served p lib post t)
    (within : Within [(0, 8)] area := by decide) (high : 8 ≤ top := by decide) :
    Served p lib post s := by
  obtain ⟨ptr, cap, buffer⟩ := h.seat.buffer
  have frame := h.seat.locals.frame
  have away : ∀ r ∈ [(0, 8)], r.1 + r.2 ≤ top := fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact high
  refine ReadyIn.make ⟨h.run, h.seat.locals⟩ texts k type makes deep arg
    avoid room (fun t x t0 _ own free _ effect ht => next t x t0 own ?_ ?_) within high
  · have moved := buffer.after effect (buffer.head.parts (rs := [(0, 8)]) frame away)
      (buffer.data.parts (rs := [(0, 8)]) frame away)
    intro ptr' cap' other
    obtain ⟨rfl, rfl⟩ := moved.same other
    intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (buffer.head.miss free).flip
    exact (buffer.data.miss free).flip
  exact ⟨ht.run, h.seat.step (rs := [(0, 8)]) effect avoid within away, h.short⟩

/-- The type of an integer that the function appends. -/
def Number (w : Word) : Prop := w = btcdAMD64Uint32TypeBase ∨ w = btcdAMD64Int32TypeBase

/-- The function appends an integer that it stored in its frame. -/
theorem number (h : On (Calls btcdAMD64BinaryWriteBase b sp g) ((off, 4, x) :: l) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (table : s.regs 0 = btcdAMD64WriterITabBase) (arg : s.regs 3 = o)
    (order : s.regs 1 = btcdAMD64LittleEndianITabBase ∧ s.regs 7 = btcdAMD64ZeroBase)
    (type : Number (s.regs 6)) (at_ : s.regs 8 = sp + word off) {c : UInt32}
    (value : x.truncate 32 = c.toBitVec) (avoid : Avoid l [(0, 48)] top)
    (place : 48 ≤ off ∧ off + 4 ≤ top ∧ off % 4 = 0)
    (small : size + 4 ≤ most) (left : cost + fee ≤ H.room start)
    (next : ∀ t, t.regs 0 = 0 → On (Runs b sp g) l (cost + fee) (size + 4)
      (msg ++ Codec.encode c) t → Served p lib post t)
    (within : Within [(0, 48)] area := by decide) (high : 48 ≤ top := by decide) :
    Served p lib post s := by
  have frame := h.seat.locals.frame
  have deep := env.deep
  have held : ShaReply.argument s.mem (sp + word off) 4 = Codec.encode c := by
    refine SerializerWord.read32 ?_
    rw [h.know (off, 4, x) (.head _)]
    exact value
  obtain ⟨ptr, cap, buffer⟩ := h.seat.buffer
  have const (t : Word × Array (BitVec 8)) (one : t ∈ constants) : Mapped t.1 t.2 s.mem :=
    (env.constants t one).now frame
  refine (env.writers.number I start start ptr cap msg _ s (fun _ => id)
    (fun _ _ => rfl) (h.run.enter frame
      (env.texts (_, btcdAMD64BinaryWrite) (by simp [texts])) deep (by omega)) table
    (const (btcdAMD64WriterITabBase, btcdAMD64WriterITab) (by simp [constants]))
    h.seat.locals.effect.grown ?_ order.1
    (const (btcdAMD64LittleEndianITabBase, btcdAMD64LittleEndianITab) (by simp [constants]))
    order.2 ?_ ?_ (h.room left) ?_ ?_ ?_).bind fun t ⟨ret, err, reply, effect⟩ => next t err ?_
  · rw [arg]
    exact h.run.buffer frame deep (by omega) buffer
  · exact type.imp
      (⟨·, const (btcdAMD64Uint32TypeBase, btcdAMD64Uint32Type) (by simp [constants])⟩)
      (⟨·, const (btcdAMD64Int32TypeBase, btcdAMD64Int32Type) (by simp [constants])⟩)
  · have := h.short
    omega
  · have align := frame.aligned
    rw [at_, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    dsimp only at align
    omega
  · rw [at_]
    exact h.run.slot frame deep place.1 place.2.1
  · rw [arg, at_]
    intro r one
    exact (((buffer.fresh r one).1).frame frame (off := off) (l := 4) place.2.1).flip
  rw [arg, at_, held] at reply
  rw [arg] at effect
  exact (h.relax (l' := l) (fun _ => .tail _) (Nat.le_refl _) (Nat.le_refl _)).back (by omega)
    buffer
    ret reply effect avoid within high (Nat.le_refl _)

end StageIn

end BtcLean.Impl.ISA.X86.Taproot
