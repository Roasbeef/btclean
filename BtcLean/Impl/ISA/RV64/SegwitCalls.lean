import BtcLean.Impl.ISA.RV64.GoType
import BtcLean.Impl.ISA.RV64.SegwitSeat

/-!
  # The two frequent calls of the btcd BIP143 serializer on RV64

  The serializer appends each field with the digest's Write method, and it
  asks the runtime for small objects. Both calls keep all of its facts.

  Checked claims:
  * A write of a readable slice extends the message by its bytes.
  * An allocation gives a zero object that misses the digest, the frame, all
    inputs and all earlier objects.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The control state at the entry of a call. -/
def Enters (base back sp g : Word) (m : Memory) (u : State) : Prop :=
  u.pc = base ∧ u.regs 1 = back ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧ u.mem = m

/-- The arguments of Write: the digest, a pointer, a length and a capacity. -/
def Sends (d src : Word) (n cap : Nat) (u : State) : Prop :=
  u.regs 10 = d ∧ u.regs 11 = src ∧ u.regs 12 = word n ∧ (u.regs 13).toNat = cap

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g tab d o back src : Word}
  {depth n cap e fee budget : Nat} {I : Word → Prop} {start first m heap : Memory} {l : Fields}
  {cost more : Nat} {msg input : List UInt8} {u : State} {post : State → Prop}

/-- Control returns behind a call. -/
def Resumes (back sp g : Word) (t : State) : Prop := t.pc = back ∧ t.regs 2 = sp ∧ t.regs 27 = g

/-- The seat after a call that extends the message. The call may write `n`
bytes above the link of its caller. -/
theorem Seat.sent (h : Seat p H sp g tab d depth I start first l cost msg m)
    (effect : GoEffect p writerAssert H sp [(d, 120), (sp + 8, n)] more m heap)
    (stream : ShaStream.At heap d input) (fits : 8 + n ≤ 200) (avoid : Avoid l [(8, n)]) :
    Seat p H sp g tab d depth I start first l (cost + more) input heap := by
  have wide : GoEffect p writerAssert H sp (area sp d) more m heap :=
    effect.mono fun x mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, .head _, .refl _⟩
      exact ⟨_, .tail _ (.head _), 8, rfl, fits⟩
  exact {
    frame := h.frame.after wide fun x mem y inside => by
      simp only [area, List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl | rfl
      · exact h.sink.apart x mem
      · simpa [word] using h.frame.spare (l := 0) (n := 200) (by dsimp only; omega) x mem
      exact h.frame.spare (l := 208) (n := 16) (by dsimp only; omega) x mem
    effect := h.effect.trans wide
    holds := fun x mem => (effect.read (h.frame.slot (avoid x mem).1) fun y inside => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · exact h.apart (avoid x mem).1
      exact h.frame.clear (l := 8) (n := n)
        ((avoid x mem).2 (8, n) (List.mem_singleton_self _)).2 (avoid x mem).1
        (by dsimp only; omega)).trans (h.holds x mem)
    sink := ⟨h.sink.toGoOwned.after effect.grown, h.sink.aligned, stream⟩
    table := effect.tables _ h.table
    cached := effect.cached h.cached }

/-- The serializer continues after each write. -/
theorem Seat.write (h : Seat p H sp g tab d depth I start first l cost msg m)
    (calls : ShaCalls p lib H e fee) (deep : e ≤ depth)
    (code : Linked p I start (btcdRV64ShaWriteBase, btcdRV64ShaWrite))
    (at_ : Enters btcdRV64ShaWriteBase back sp g m u) (args : Sends d src input.length cap u)
    (even : back &&& ~~~1 = back) (enough : input.length ≤ cap) (legal : cap < 2 ^ 63)
    (source : Source p H ⟨sp, depth, 224⟩ m src input.length)
    (apart : DisjointRead d 120 src input.length)
    (bytes : ShaReply.argument m src (word input.length) = input)
    (short : msg.length + input.length < 2 ^ 61) (avoid : Avoid l [(8, 32)])
    (next : ∀ t, Resumes back sp g t →
      GoEffect p writerAssert H sp [(d, 120), (sp + 8, 32)] 0 m t.mem →
      Seat p H sp g tab d depth I start first l cost (msg ++ input) t.mem → Served p lib post t) :
    Served p lib post u := by
  obtain ⟨pc, rfl, rfl, rfl, rfl⟩ := at_
  obtain ⟨rfl, rfl, a2, a3⟩ := args
  have enter := h.frame.enter (d := e) (top := 40) deep (by dsimp only; omega)
  refine (calls.write I start msg input _ ⟨pc, code.now h.frame, even, enter⟩
    (h.sink.enter h.frame deep (by dsimp only; omega)) short a2 (by omega) (by omega)
    (source.enter h.frame deep (by dsimp only; omega)) (.single apart)
    (by rw [a2]; exact bytes)).run fun t ⟨resume, stream, effect⟩ => ?_
  exact next t resume effect (h.sent effect stream (by decide) avoid)

/-- The serializer continues after each allocation. -/
theorem Seat.make (h : Seat p H sp g tab d depth I start first l cost msg m) (k : GoType)
    (makes : GoType.Makes p lib H e) (deep : e ≤ depth)
    (code : Linked p I start (btcdRV64NewObjectBase, btcdRV64NewObject))
    (type : Constant p I start (k.base, k.image))
    (at_ : Enters btcdRV64NewObjectBase back sp g m u) (arg : u.regs 10 = k.base)
    (even : back &&& ~~~1 = back) (room : cost + H.charge k.size ≤ H.room first)
    (avoid : Avoid l [(8, 8)])
    (next : ∀ t o, Resumes back sp g t → t.regs 10 = o →
    GoOwned p H ⟨sp, depth, 224⟩ I o k.size t.mem →
      (∀ i, i < k.size → ¬H.live m (o + word i)) →
      (∀ i, i < k.size → ¬H.live first (o + word i)) →
      (∀ i, i < k.size → t.mem (o + word i) = 0) →
      GoEffect p writerAssert H sp [(sp + 8, 8)] (H.charge k.size) m t.mem →
      Seat p H sp g tab d depth I start first l (cost + H.charge k.size) msg t.mem →
      Served p lib post t) :
    Served p lib post u := by
  obtain ⟨pc, rfl, rfl, rfl, rfl⟩ := at_
  have enter := h.frame.enter (d := e) (top := 16) deep (by dsimp only; omega)
  have left := h.effect.grown.room
  refine (makes k I start _ ⟨pc, code.now h.frame, even, enter⟩ arg (type.now h.frame) type.1
    (by omega)).run fun t ⟨resume, _, read, write, free, live, zero, effect⟩ => ?_
  refine next t _ resume rfl (.fresh h.frame read write free live) free
    (fun i hi old => free i hi (h.effect.grown.live _ old)) zero effect ?_
  exact h.local (rs := [(8, 8)]) effect avoid (by decide)

end BtcLean.Impl.ISA.RV64.Segwit
