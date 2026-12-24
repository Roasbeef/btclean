import BtcLean.Impl.ISA.GoSink
import BtcLean.Impl.ISA.RV64.SegwitArgs
import BtcLean.Impl.ISA.RV64.ShaCalls

/-!
  # The running BIP143 serializer of btcd on RV64

  Between two calls the serializer relies on the words that it saved in its
  frame, on the digest behind its writer and on its inputs. Its stores go to
  its own frame, to objects that it allocated, and to nothing else.

  Checked claims:
  * The facts survive every store of the serializer and every library call.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Fields of the frame, each with its offset, its width and its value. -/
abbrev Fields := List (Nat × Nat × Word)

/-- The frame holds these fields. -/
def Holds (m : Memory) (sp : Word) (l : Fields) : Prop :=
  ∀ q ∈ l, readLE m (sp + word q.1) q.2.1 = q.2.2

/-- The words that the prologue saves. -/
def saved (link tab w : Word) (v : Args) : Fields :=
  [(0, 8, link), (56, 4, v.hashType.toBitVec.zeroExtend 64), (80, 8, v.size), (88, 8, v.cap),
    (96, 8, v.index), (104, 8, v.amount), (128, 8, v.tx), (136, 8, v.script),
    (144, 8, v.hashes), (208, 8, tab), (216, 8, w)]

/-- The digest, the frame of the serializer and the argument slots of its
caller. The caller's link at offset 200 is not among them. -/
def area (sp d : Word) : List (Word × Nat) := [(d, 120), (sp, 200), (sp + 208, 16)]

/-- The fields avoid the ranges at these offsets. -/
def Avoid (l : Fields) (rs : List (Nat × Nat)) : Prop :=
  ∀ q ∈ l, q.1 + q.2.1 ≤ 224 ∧ ∀ r ∈ rs, r.1 + r.2 ≤ 224 ∧ (r.1 + r.2 ≤ q.1 ∨ q.1 + q.2.1 ≤ r.1)

instance instDecidableAvoid (l : Fields) (rs : List (Nat × Nat)) : Decidable (Avoid l rs) :=
  inferInstanceAs (Decidable (∀ q ∈ l, _ ∧ ∀ r ∈ rs, _ ∧ _))

/-- The serializer with the frame `sp` and the digest `d`, after it wrote the
message `msg`. -/
structure Seat (p : Permissions) (H : GoHeap) (sp g tab d : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (l : Fields) (cost : Nat) (msg : List UInt8) (m : Memory) : Prop where
  /-- The frame is available, and the inputs are unchanged. -/
  frame : GoFrame p H ⟨sp, depth, 224⟩ g I start m
  /-- The changes since the entry. -/
  effect : GoEffect p writerAssert H sp (area sp d) cost first m
  /-- The saved words. -/
  holds : Holds m sp l
  /-- The digest holds the message. -/
  sink : GoSink p H ⟨sp, depth, 224⟩ I d msg m
  /-- The writer's method table. -/
  table : writerAssert.Table p H m tab
  /-- The cache of the assertion is valid. -/
  cached : writerAssert.Cached p H m

variable {p : Permissions} {H : GoHeap} {sp g tab d o : Word} {depth n : Nat} {I : Word → Prop}
  {start first m heap : Memory} {l : Fields} {cost more : Nat} {msg : List UInt8}
  {rs : List (Nat × Nat)}

/-- The serializer's ranges cover its own fields. -/
theorem Seat.apart (h : Seat p H sp g tab d depth I start first l cost msg m) {off k : Nat}
    (fits : off + k ≤ 224) : DisjointRead d 120 (sp + word off) k :=
  (h.sink.toGoOwned.frame h.frame (off := off) fits).flip

/-- A step that spares the digest keeps the seat. The step may write listed
ranges of the frame and an object that was free at the start. -/
theorem Seat.step (h : Seat p H sp g tab d depth I start first l cost msg m)
    (e : GoEffect p writerAssert H sp ((o, n) :: rs.map fun r => (sp + word r.1, r.2)) more m heap)
    (free : ∀ i, i < n → ¬H.live first (o + word i)) (own : GoOwned p H ⟨sp, depth, 224⟩ I o n m)
    (apart : DisjointRead o n d 120) (avoid : Avoid l rs)
    (inside : ∀ r ∈ rs, r.1 + r.2 ≤ 200) :
    Seat p H sp g tab d depth I start first l (cost + more) msg heap := by
  have low := (h.frame.held.base h.frame.held.write).1
  have fits (r) (mem : r ∈ rs) : r.1 + r.2 ≤ 224 := by have := inside r mem; omega
  have spare (x) (mem : I x) : Outside ((o, n) :: rs.map fun r => (sp + word r.1, r.2)) x := by
    intro r one
    rcases List.mem_cons.mp one with rfl | one
    · exact own.apart x mem
    obtain ⟨q, inner, rfl⟩ := List.mem_map.mp one
    exact h.frame.spare (fits q inner) x mem
  exact {
    frame := h.frame.after e spare
    effect := h.effect.absorb free (e.mono fun r one => by
      rcases List.mem_cons.mp one with rfl | one
      · exact ⟨_, .head _, .refl _⟩
      obtain ⟨q, inner, rfl⟩ := List.mem_map.mp one
      exact ⟨(sp, 200), by simp [area], q.1, rfl, inside q inner⟩)
    holds := fun q mem => (e.read (h.frame.slot (avoid q mem).1) fun r one => by
      rcases List.mem_cons.mp one with rfl | one
      · exact (own.frame h.frame (avoid q mem).1).flip
      obtain ⟨r, inner, rfl⟩ := List.mem_map.mp one
      exact h.frame.clear ((avoid q mem).2 r inner).2 (avoid q mem).1 (fits r inner)).trans
        (h.holds q mem)
    sink := h.sink.after e fun r one => by
      rcases List.mem_cons.mp one with rfl | one
      · exact apart
      obtain ⟨r, inner, rfl⟩ := List.mem_map.mp one
      exact h.sink.toGoOwned.frame h.frame (fits r inner)
    table := e.tables tab h.table
    cached := e.cached h.cached }

/-- A step that writes only listed ranges of the frame. -/
theorem Seat.local (h : Seat p H sp g tab d depth I start first l cost msg m)
    (e : GoEffect p writerAssert H sp (rs.map fun r => (sp + word r.1, r.2)) more m heap)
    (avoid : Avoid l rs) (inside : ∀ r ∈ rs, r.1 + r.2 ≤ 200) :
    Seat p H sp g tab d depth I start first l (cost + more) msg heap := by
  refine h.step (o := d) (n := 0) (rs := rs) (e.mono fun r one => ⟨r, .tail _ one, .refl _⟩)
    (fun _ i => absurd i (Nat.not_lt_zero _)) ?_ (fun _ _ => Nat.zero_le _) avoid inside
  have own := h.sink.toGoOwned
  have low := own.read.1
  have none {P : Word → Prop} : Span P d 0 := ⟨by omega, fun _ i => absurd i (Nat.not_lt_zero _)⟩
  exact ⟨none, none, none, none, fun _ _ => Nat.zero_le _⟩

/-- One store to the frame. -/
theorem Seat.put (h : Seat p H sp g tab d depth I start first l cost msg m) (off k : Nat) (w : Word)
    (avoid : Avoid l [(off, k)]) (inside : off + k ≤ 200) :
    Seat p H sp g tab d depth I start first l cost msg (storeLE k m (sp + word off) w) := by
  have change : Changes [(sp + word off, k)] m (storeLE k m (sp + word off) w) :=
    .store (off := 0) (List.mem_singleton_self _) (by omega) (BitVec.add_zero _).symm _ _
  have e := h.frame.own (C := writerAssert) (rs := [(sp + word off, k)])
    (by change off + k ≤ 224; omega) ⟨_, List.mem_singleton_self _, .refl _⟩ change
  exact h.local (rs := [(off, k)]) e avoid (by simpa using inside)

/-- A field that was just stored joins the list. -/
theorem Holds.cons {q : Nat × Nat × Word} (h : Holds m sp l)
    (new : readLE m (sp + word q.1) q.2.1 = q.2.2) : Holds m sp (q :: l) := by
  intro r mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact new
  exact h r mem

/-- The seat with one more field. -/
theorem Seat.know (h : Seat p H sp g tab d depth I start first l cost msg m) (q : Nat × Nat × Word)
    (new : readLE m (sp + word q.1) q.2.1 = q.2.2) :
    Seat p H sp g tab d depth I start first (q :: l) cost msg m :=
    { h with holds := h.holds.cons new }

/-- The seat with fewer fields. -/
theorem Seat.forget (h : Seat p H sp g tab d depth I start first l cost msg m) (k : Fields)
    (sub : ∀ q ∈ k, q ∈ l) : Seat p H sp g tab d depth I start first k cost msg m :=
  { h with holds := fun q mem => h.holds q (sub q mem) }

/-- An aligned field of the frame can be read. -/
theorem Seat.get (h : Seat p H sp g tab d depth I start first l cost msg m) {q : Word} {k : Nat}
    (slot : Slot 224 q k) : DataAccess p.readable (sp + q) k := h.frame.get slot

/-- An aligned field of the frame can be written. -/
theorem Seat.grant (h : Seat p H sp g tab d depth I start first l cost msg m) {q : Word} {k : Nat}
    (slot : Slot 224 q k) : DataAccess p.writable (sp + q) k := h.frame.grant slot

/-- The method table holds the entry of Write. -/
theorem Seat.method (h : Seat p H sp g tab d depth I start first l cost msg m) :
    DataAccess p.readable (tab + 24) 8 ∧ readLE m (tab + 24) 8 = btcdRV64ShaWriteBase := by
  obtain ⟨⟨align, read, -⟩, value⟩ := h.table
  refine ⟨⟨?_, read.field 24 8 (by decide)⟩, value⟩
  rw [BitVec.toNat_add]
  change (_ + 24) % _ % 8 = 0
  omega

end BtcLean.Impl.ISA.RV64.Segwit
