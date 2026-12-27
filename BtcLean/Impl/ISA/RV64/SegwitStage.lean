import BtcLean.Impl.ISA.RV64.SegwitCalls

/-!
  # The state between two fields of the btcd BIP143 serializer on RV64

  The serializer keeps two objects for its whole run: eight bytes of scratch
  and a zero hash. The facts about them, the frame and the message hold
  between any two of its calls.

  Checked claims:
  * Every write of a slice, every new object and every store to an object of
    the serializer keeps these facts.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

/-- An object of the serializer that is not the digest. It was free at the
start. -/
def Own (p : Permissions) (H : GoHeap) (sp d : Word) (depth : Nat) (I : Word → Prop)
    (first : Memory) (o : Word) (n : Nat) (m : Memory) : Prop :=
  GoOwned p H ⟨sp, depth, 224⟩ I o n m ∧ DisjointRead o n d 120 ∧
    ∀ i, i < n → ¬H.live first (o + word i)

/-- The state of the serializer at one program counter. -/
structure Stage (p : Permissions) (H : GoHeap) (sp g tab d : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (o z pc : Word) (l : Fields) (cost size : Nat) (msg : List UInt8)
    (s : State) : Prop where
  /-- The program counter. -/
  pc : s.pc = pc
  /-- The stack pointer. -/
  stack : s.regs 2 = sp
  /-- The goroutine. -/
  thread : s.regs 27 = g
  /-- The frame and the digest. -/
  seat : Seat p H sp g tab d depth I start first l cost msg s.mem
  /-- A bound for the length of the message. -/
  short : msg.length ≤ size
  /-- The scratch object. -/
  cell : Own p H sp d depth I first o 8 s.mem
  /-- The object for the zero hash. -/
  zero : Own p H sp d depth I first z 32 s.mem
  /-- It is still zero. -/
  clean : ∀ i, i < 32 → s.mem (z + word i) = 0
  /-- The two objects are different. -/
  apart : DisjointRead o 8 z 32

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g tab d o z a b src q : Word}
  {depth n k cap e fee cost more size : Nat} {I : Word → Prop} {start first m heap : Memory}
  {l l' : Fields} {msg msg' input : List UInt8} {s t u : State} {post : State → Prop}
  {rs : List (Word × Nat)}

/-- An object stays one while the heap grows. -/
theorem Own.after (h : Own p H sp d depth I first q n m) (grown : H.Grown cost m heap) :
    Own p H sp d depth I first q n heap := ⟨h.1.after grown, h.2⟩

namespace Stage

/-- A step that spares the zero hash and keeps the seat keeps the stage. -/
theorem move (h : Stage p H sp g tab d depth I start first o z a l cost size msg s)
    (e : GoEffect p writerAssert H sp rs k s.mem t.mem) (clear : Clear rs z 32)
    (seat : Seat p H sp g tab d depth I start first l' more msg' t.mem)
    (at_ : t.pc = b ∧ t.regs 2 = sp ∧ t.regs 27 = g) (short : msg'.length ≤ n) :
    Stage p H sp g tab d depth I start first o z b l' more n msg' t where
  pc := at_.1
  stack := at_.2.1
  thread := at_.2.2
  seat := seat
  short := short
  cell := h.cell.after e.grown
  zero := h.zero.after e.grown
  clean i hi := (e.kept _ (h.zero.1.safe.2 i hi) fun r mem => clear r mem i hi).trans (h.clean i hi)
  apart := h.apart

/-- A range of the frame spares the zero hash. -/
theorem slot (h : Stage p H sp g tab d depth I start first o z a l cost size msg s) {off : Nat}
    (fits : off + n ≤ 224) : DisjointRead (sp + word off) n z 32 := h.zero.1.frame h.seat.frame fits

/-- The stage needs only the state's memory and three registers. -/
theorem goto (h : Stage p H sp g tab d depth I start first o z a l cost size msg s)
    (at_ : t.pc = b ∧ t.regs 2 = sp ∧ t.regs 27 = g) (same : t.mem = s.mem) :
    Stage p H sp g tab d depth I start first o z b l cost size msg t := by
  refine h.move (rs := []) (k := 0) (by rw [same]; exact .refl) (fun _ mem => by cases mem)
    (by rw [same]; exact h.seat) at_ h.short

/-- The serializer appends a slice. -/
theorem write (h : Stage p H sp g tab d depth I start first o z a l cost size msg s)
    (calls : ShaCalls p lib H e fee) (deep : e ≤ depth)
    (code : Linked p I start (btcdRV64ShaWriteBase, btcdRV64ShaWrite)) (same : s.mem = m)
    (at_ : Enters btcdRV64ShaWriteBase b sp g m u) (args : Sends d src input.length cap u)
    (even : b &&& ~~~1 = b) (enough : input.length ≤ cap)
    (source : Source p H ⟨sp, depth, 224⟩ m src input.length)
    (apart : DisjointRead d 120 src input.length)
    (bytes : ShaReply.argument m src (word input.length) = input)
    (small : size + input.length < 2 ^ 61) (avoid : Avoid l [(8, 32)])
    (next : ∀ t, Stage p H sp g tab d depth I start first o z b l cost (size + input.length)
      (msg ++ input) t → Served p lib post t)
    (legal : cap < 2 ^ 63 := by decide) : Served p lib post u := by
  subst same
  have short := h.short
  refine h.seat.write calls deep code at_ args even enough legal source apart bytes (by omega) avoid
    fun t back effect seat => next t (h.move effect ?_ seat back ?_)
  · intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact h.zero.2.1.flip
    exact h.slot (off := 8) (by decide : 8 + 32 ≤ 224)
  rw [List.length_append]
  omega

/-- A store to an object of the serializer. -/
theorem object (h : Stage p H sp g tab d depth I start first o z a l cost size msg s)
    (own : Own p H sp d depth I first q n s.mem) (writes : Changes [(q, n)] s.mem t.mem)
    (apart : DisjointRead q n z 32) (at_ : t.pc = b ∧ t.regs 2 = sp ∧ t.regs 27 = g)
    (avoid : Avoid l []) : Stage p H sp g tab d depth I start first o z b l cost size msg t := by
  have e : GoEffect p writerAssert H sp [(q, n)] 0 s.mem t.mem :=
    own.1.own (List.mem_singleton_self _) writes
  exact h.move e (.single apart) (h.seat.step (rs := []) e own.2.2 own.1 own.2.1 avoid
    (fun _ mem => by cases mem)) at_ h.short

/-- A store to the frame. The new word joins the known fields. -/
theorem put (h : Stage p H sp g tab d depth I start first o z a l cost size msg s)
    (off k : Nat) (w x : Word) (mem : t.mem = storeLE k s.mem (sp + word off) w)
    (avoid : Avoid l [(off, k)]) (inside : off + k ≤ 200)
    (value : readLE t.mem (sp + word off) k = x)
    (at_ : t.pc = b ∧ t.regs 2 = sp ∧ t.regs 27 = g) :
    Stage p H sp g tab d depth I start first o z b ((off, k, x) :: l) cost size msg t := by
  have change : Changes [(sp + word off, k)] s.mem t.mem := by
    rw [mem]
    exact .store (off := 0) (List.mem_singleton_self _) (by omega) (BitVec.add_zero _).symm _ _
  have e : GoEffect p writerAssert H sp [(sp + word off, k)] 0 s.mem t.mem :=
    h.seat.frame.own (by change off + k ≤ 224; omega) ⟨_, List.mem_singleton_self _, .refl _⟩ change
  refine h.move e (.single (h.slot (by omega))) (Seat.know ?_ (off, k, x) value) at_ h.short
  rw [mem]
  exact h.seat.put off k w avoid inside

/-- Some known fields are no longer needed. -/
theorem forget (h : Stage p H sp g tab d depth I start first o z a l cost size msg s)
    (sub : ∀ q ∈ l', q ∈ l) : Stage p H sp g tab d depth I start first o z a l' cost size msg s :=
  { h with seat := h.seat.forget l' sub }

/-- A larger cost is also a bound. -/
theorem weaken (h : Stage p H sp g tab d depth I start first o z a l cost size msg s)
    (le : cost ≤ more) (le' : size ≤ n) :
    Stage p H sp g tab d depth I start first o z a l more n msg s :=
  { h with
    seat := { h.seat with effect := h.seat.effect.weaken le }
    short := h.short.trans le' }

/-- A new object. -/
theorem make (h : Stage p H sp g tab d depth I start first o z a l cost size msg s) (k : GoType)
    (makes : GoType.Makes p lib H e) (deep : e ≤ depth)
    (code : Linked p I start (btcdRV64NewObjectBase, btcdRV64NewObject))
    (type : Constant p I start (k.base, k.image)) (same : s.mem = m)
    (at_ : Enters btcdRV64NewObjectBase b sp g m u) (arg : u.regs 10 = k.base)
    (even : b &&& ~~~1 = b) (room : cost + H.charge k.size ≤ H.room first)
    (avoid : Avoid l [(8, 8)])
    (next : ∀ t q, t.regs 10 = q → Own p H sp d depth I first q k.size t.mem →
      DisjointRead q k.size z 32 → (∀ i, i < k.size → t.mem (q + word i) = 0) →
      Stage p H sp g tab d depth I start first o z b l (cost + H.charge k.size) size msg t →
      Served p lib post t) : Served p lib post u := by
  subst same
  refine h.seat.make k makes deep code type at_ arg even room avoid
    fun t q back at10 own free free' zero effect seat => ?_
  refine next t q at10 ⟨own, h.seat.sink.toGoOwned.miss free, free'⟩ (h.zero.1.miss free) zero
    (h.move effect (.single (h.slot (off := 8) (by decide))) seat back h.short)

end Stage

end BtcLean.Impl.ISA.RV64.Segwit
