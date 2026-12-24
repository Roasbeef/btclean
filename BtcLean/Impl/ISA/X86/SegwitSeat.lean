import BtcLean.Impl.ISA.GoSink
import BtcLean.Impl.ISA.X86.ShaCalls
import BtcLean.Impl.ISA.SegwitArgs
import BtcLean.Impl.ISA.SegwitFields
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.X86.SegwitPrologue

/-!
  # The running BIP143 serializer of btcd on x86-64

  Between two calls the serializer relies on the words that it saved in its
  frame, on the digest behind its writer and on its inputs. Its stores go to
  its own frame, to objects that it allocated, and to nothing else.

  Checked claims:
  * The facts survive every store of the serializer and every library call.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The fields avoid the ranges at these offsets inside the 208 bytes of the
frame and of the argument slots. -/
abbrev Avoids (l : Fields) (rs : List (Nat × Nat)) : Prop := Avoid l rs 208

/-- The words that the prologue saves, and the return address. The pair `link`
holds the return address and the frame pointer of the caller. -/
def saved (link : Word × Word) (tab w : Word) (v : Args) : Fields :=
  [(184, 8, link.1), (176, 8, link.2), (52, 4, v.hashType.toBitVec.zeroExtend 64),
    (64, 8, v.size), (72, 8, v.cap), (80, 8, v.index), (88, 8, v.amount), (104, 8, v.tx),
    (112, 8, v.script), (120, 8, v.hashes), (192, 8, tab), (200, 8, w)]

/-- The digest, the frame of the serializer and the argument slots of its
caller. The return address at offset 184 is not among them. -/
def area (sp d : Word) : List (Word × Nat) := [(d, 120), (sp, 184), (sp + 192, 16)]

/-- The serializer with the frame `sp` and the digest `d`, after it wrote the
message `msg`. -/
structure Seat (p : Permissions) (H : GoHeap) (sp g tab d : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (l : Fields) (cost : Nat) (msg : List UInt8) (m : Memory) : Prop where
  /-- The frame is available, and the inputs are unchanged. -/
  frame : GoFrame p H ⟨sp, depth, 208⟩ g I start m
  /-- The changes since the entry. -/
  effect : GoEffect p writerAssert H sp (area sp d) cost first m
  /-- The saved words. -/
  holds : Holds m sp l
  /-- The digest holds the message. -/
  sink : GoSink p H ⟨sp, depth, 208⟩ I d msg m
  /-- The writer's method table. -/
  table : writerAssert.Table p H m tab
  /-- The cache of the assertion is valid. -/
  cached : writerAssert.Cached p H m

variable {p : Permissions} {H : GoHeap} {sp g tab d o : Word} {depth n : Nat} {I : Word → Prop}
  {start first m heap : Memory} {l : Fields} {cost more : Nat} {msg : List UInt8}
  {rs : List (Nat × Nat)}

/-- The serializer's ranges cover its own fields. -/
theorem Seat.apart (h : Seat p H sp g tab d depth I start first l cost msg m) {off k : Nat}
    (fits : off + k ≤ 208) : DisjointRead d 120 (sp + word off) k :=
  (h.sink.toGoOwned.frame h.frame (off := off) fits).flip

/-- A step that spares the digest keeps the seat. The step may write listed
ranges of the frame and an object that was free at the start. -/
theorem Seat.step (h : Seat p H sp g tab d depth I start first l cost msg m)
    (e : GoEffect p writerAssert H sp ((o, n) :: rs.map fun r => (sp + word r.1, r.2)) more m heap)
    (free : ∀ i, i < n → ¬H.live first (o + word i)) (own : GoOwned p H ⟨sp, depth, 208⟩ I o n m)
    (apart : DisjointRead o n d 120) (avoid : Avoids l rs)
    (inside : ∀ r ∈ rs, r.1 + r.2 ≤ 184) :
    Seat p H sp g tab d depth I start first l (cost + more) msg heap := by
  have low := (h.frame.held.base h.frame.held.write).1
  have fits (r) (mem : r ∈ rs) : r.1 + r.2 ≤ 208 := by have := inside r mem; omega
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
      exact ⟨(sp, 184), by simp [area], q.1, rfl, inside q inner⟩)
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
    (avoid : Avoids l rs) (inside : ∀ r ∈ rs, r.1 + r.2 ≤ 184) :
    Seat p H sp g tab d depth I start first l (cost + more) msg heap := by
  refine h.step (o := d) (n := 0) (rs := rs) (e.mono fun r one => ⟨r, .tail _ one, .refl _⟩)
    (fun _ i => absurd i (Nat.not_lt_zero _)) ?_ (fun _ _ => Nat.zero_le _) avoid inside
  have own := h.sink.toGoOwned
  have low := own.read.1
  have none {P : Word → Prop} : Span P d 0 := ⟨by omega, fun _ i => absurd i (Nat.not_lt_zero _)⟩
  exact ⟨none, none, none, none, fun _ _ => Nat.zero_le _⟩

/-- One store to the frame. -/
theorem Seat.put (h : Seat p H sp g tab d depth I start first l cost msg m) (off k : Nat) (w : Word)
    (avoid : Avoids l [(off, k)]) (inside : off + k ≤ 184) :
    Seat p H sp g tab d depth I start first l cost msg (storeLE k m (sp + word off) w) := by
  have change : Changes [(sp + word off, k)] m (storeLE k m (sp + word off) w) :=
    .store (off := 0) (List.mem_singleton_self _) (by omega) (BitVec.add_zero _).symm _ _
  have e := h.frame.own (C := writerAssert) (rs := [(sp + word off, k)])
    (by change off + k ≤ 208; omega) ⟨_, List.mem_singleton_self _, .refl _⟩ change
  exact h.local (rs := [(off, k)]) e avoid (by simpa using inside)

/-- The seat with one more field. -/
theorem Seat.know (h : Seat p H sp g tab d depth I start first l cost msg m) (q : Nat × Nat × Word)
    (new : readLE m (sp + word q.1) q.2.1 = q.2.2) :
    Seat p H sp g tab d depth I start first (q :: l) cost msg m :=
    { h with holds := h.holds.cons new }

/-- The seat with fewer fields. -/
theorem Seat.forget (h : Seat p H sp g tab d depth I start first l cost msg m) (k : Fields)
    (sub : ∀ q ∈ k, q ∈ l) : Seat p H sp g tab d depth I start first k cost msg m :=
  { h with holds := fun q mem => h.holds q (sub q mem) }

/-- A field of the frame can be read. -/
theorem Seat.get (user : Canonical p)
    (h : Seat p H sp g tab d depth I start first l cost msg m) {q : Word} {k : Nat}
    (slot : Slot q k) : UserSpan p.readable (sp + q) k := Segwit.get user h.frame slot

/-- A field of the frame can be written. -/
theorem Seat.grant (user : Canonical p)
    (h : Seat p H sp g tab d depth I start first l cost msg m) {q : Word} {k : Nat}
    (slot : Slot q k) : UserSpan p.writable (sp + q) k := Segwit.grant user h.frame slot

/-- The method table holds the entry of Write. -/
theorem Seat.method (user : Canonical p)
    (h : Seat p H sp g tab d depth I start first l cost msg m) :
    UserSpan p.readable (tab + 24) 8 ∧ readLE m (tab + 24) 8 = btcdAMD64ShaWriteBase :=
  ⟨user.read (h.table.1.2.1.field 24 8 (by decide)), h.table.2⟩

end BtcLean.Impl.ISA.X86.Segwit
