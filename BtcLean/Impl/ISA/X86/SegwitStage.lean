import BtcLean.Impl.ISA.X86.SegwitCalls

/-!
  # The state between two fields of the btcd BIP143 serializer on x86-64

  The serializer keeps two objects for its whole run: eight bytes of scratch
  and a zero hash. The facts about them, the frame and the message hold
  between any two of its calls.

  Checked claims:
  * Every write of a slice, every new object and every store to an object of
    the serializer keeps these facts.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

/-- An object of the serializer that is not the digest. It was free at the
start. -/
def Own (p : Permissions) (H : GoHeap) (sp d : Word) (depth : Nat) (I : Word → Prop)
    (first : Memory) (o : Word) (n : Nat) (m : Memory) : Prop :=
  GoOwned p H ⟨sp, depth, 208⟩ I o n m ∧ DisjointRead o n d 120 ∧
    ∀ i, i < n → ¬H.live first (o + word i)

/-- The state of the serializer at one program counter. -/
structure Stage (p : Permissions) (H : GoHeap) (sp g tab d : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (o z pc : Word) (l : Fields) (cost size : Nat) (msg : List UInt8)
    (s : State) : Prop where
  /-- The program counter and the fixed registers. -/
  run : Runs pc sp g s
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
    (at_ : Runs b sp g t) (short : msg'.length ≤ n) :
    Stage p H sp g tab d depth I start first o z b l' more n msg' t where
  run := at_
  seat := seat
  short := short
  cell := h.cell.after e.grown
  zero := h.zero.after e.grown
  clean i hi := (e.kept _ (h.zero.1.safe.2 i hi) fun r mem => clear r mem i hi).trans (h.clean i hi)
  apart := h.apart

/-- A range of the frame spares the zero hash. -/
theorem slot (h : Stage p H sp g tab d depth I start first o z a l cost size msg s) {off : Nat}
    (fits : off + n ≤ 208) : DisjointRead (sp + word off) n z 32 := h.zero.1.frame h.seat.frame fits

/-- The lowest bytes of the frame spare the zero hash. -/
theorem low (h : Stage p H sp g tab d depth I start first o z a l cost size msg s)
    (fits : n ≤ 208) : DisjointRead sp n z 32 := by
  simpa [word] using h.slot (off := 0) (n := n) (by omega)

/-- The stage needs only the state's memory and the fixed registers. -/
theorem goto (h : Stage p H sp g tab d depth I start first o z a l cost size msg s)
    (at_ : Runs b sp g t) (same : t.mem = s.mem) :
    Stage p H sp g tab d depth I start first o z b l cost size msg t := by
  refine h.move (rs := []) (k := 0) (by rw [same]; exact .refl) (fun _ mem => by cases mem)
    (by rw [same]; exact h.seat) at_ h.short

/-- The serializer appends a slice. -/
theorem write (h : Stage p H sp g tab d depth I start first o z a l cost size msg s)
    (calls : ShaCalls p lib H e fee) (deep : 8 + e ≤ depth)
    (code : Linked p I start (btcdAMD64ShaWriteBase, btcdAMD64ShaWrite)) (same : s.mem = m)
    (at_ : Enters btcdAMD64ShaWriteBase b sp g m u) (args : Sends d src input.length cap u)
    (canonical : b.toNat < 2 ^ 47) (enough : input.length ≤ cap)
    (source : Source p H ⟨sp, depth, 208⟩ m src input.length)
    (apart : DisjointRead d 120 src input.length)
    (bytes : ShaReply.argument m src (word input.length) = input)
    (small : size + input.length < 2 ^ 61) (avoid : Avoids l [(0, 32)])
    (next : ∀ t, Stage p H sp g tab d depth I start first o z b l cost (size + input.length)
      (msg ++ input) t → Served p lib post t) (legal : cap < 2 ^ 63 := by decide) :
    Served p lib post u := by
  subst same
  have short := h.short
  refine h.seat.write calls deep code at_ args canonical ⟨enough, legal⟩ source apart bytes
    (by omega) avoid fun t back effect seat => next t (h.move effect ?_ seat back ?_)
  · intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact h.zero.2.1.flip
    exact h.low (by decide : 32 ≤ 208)
  rw [List.length_append]
  omega

/-- A store to an object of the serializer. -/
theorem object (h : Stage p H sp g tab d depth I start first o z a l cost size msg s)
    (own : Own p H sp d depth I first q n s.mem) (writes : Changes [(q, n)] s.mem t.mem)
    (apart : DisjointRead q n z 32) (at_ : Runs b sp g t)
    (avoid : Avoids l []) : Stage p H sp g tab d depth I start first o z b l cost size msg t := by
  have e : GoEffect p writerAssert H sp [(q, n)] 0 s.mem t.mem :=
    own.1.own (List.mem_singleton_self _) writes
  exact h.move e (.single apart) (h.seat.step (rs := []) e own.2.2 own.1 own.2.1 avoid
    (fun _ mem => by cases mem)) at_ h.short

/-- A store to the frame. The new word joins the known fields. -/
theorem put (h : Stage p H sp g tab d depth I start first o z a l cost size msg s)
    (off k : Nat) (w x : Word) (mem : t.mem = storeLE k s.mem (sp + word off) w)
    (avoid : Avoids l [(off, k)]) (inside : off + k ≤ 184)
    (value : readLE t.mem (sp + word off) k = x)
    (at_ : Runs b sp g t) :
    Stage p H sp g tab d depth I start first o z b ((off, k, x) :: l) cost size msg t := by
  have change : Changes [(sp + word off, k)] s.mem t.mem := by
    rw [mem]
    exact .store (off := 0) (List.mem_singleton_self _) (by omega) (BitVec.add_zero _).symm _ _
  have e : GoEffect p writerAssert H sp [(sp + word off, k)] 0 s.mem t.mem :=
    h.seat.frame.own (by change off + k ≤ 208; omega) ⟨_, List.mem_singleton_self _, .refl _⟩ change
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
    (makes : GoType.Makes p lib H e) (deep : 8 + e ≤ depth)
    (code : Linked p I start (btcdAMD64NewObjectBase, btcdAMD64NewObject))
    (type : Constant p I start (k.base, k.image)) (same : s.mem = m)
    (at_ : Enters btcdAMD64NewObjectBase b sp g m u) (arg : u.regs 0 = k.base)
    (canonical : b.toNat < 2 ^ 47) (room : cost + H.charge k.size ≤ H.room first)
    (avoid : Avoids l [(0, 8)])
    (next : ∀ t q, t.regs 0 = q → Own p H sp d depth I first q k.size t.mem →
      DisjointRead q k.size z 32 → (∀ i, i < k.size → t.mem (q + word i) = 0) →
      Stage p H sp g tab d depth I start first o z b l (cost + H.charge k.size) size msg t →
      Served p lib post t) : Served p lib post u := by
  subst same
  refine h.seat.make k makes deep code type at_ arg canonical room avoid
    fun t q back at10 own free free' zero effect seat => ?_
  refine next t q at10 ⟨own, h.seat.sink.toGoOwned.miss free, free'⟩ (h.zero.1.miss free) zero
    (h.move effect (.single (h.low (by decide : 8 ≤ 208))) seat back h.short)

end Stage

end BtcLean.Impl.ISA.X86.Segwit
