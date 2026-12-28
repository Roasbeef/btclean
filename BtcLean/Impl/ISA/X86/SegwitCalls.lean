import BtcLean.Impl.ISA.X86.GoType
import BtcLean.Impl.ISA.X86.GoPush
import BtcLean.Impl.ISA.X86.SegwitSeat

/-!
  # The two frequent calls of the btcd BIP143 serializer on x86-64

  The serializer appends each field with the digest's Write method, and it
  asks the runtime for small objects. Both calls keep all of its facts.

  Checked claims:
  * A write of a readable slice extends the message by its bytes.
  * An allocation gives a zero object that misses the digest, the frame, all
    inputs and all earlier objects.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The arguments of Write: the digest, a pointer, a length and a capacity. -/
def Sends (d src : Word) (n cap : Nat) (u : State) : Prop :=
  u.regs 0 = d ∧ u.regs 3 = src ∧ u.regs 1 = word n ∧ (u.regs 7).toNat = cap

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g tab d o back src : Word}
  {depth n cap e fee budget : Nat} {I : Word → Prop} {start first m heap : Memory} {l : Fields}
  {cost more : Nat} {msg input : List UInt8} {u : State} {post : State → Prop}

/-- The seat after a call that extends the message. The call may write `n`
bytes from the stack pointer of its caller. -/
theorem Seat.sent (h : Seat p H sp g tab d depth I start first l cost msg m)
    (effect : GoEffect p writerAssert H sp [(d, 120), (sp, n)] more m heap)
    (stream : ShaStream.At heap d input) (fits : n ≤ 184) (avoid : Avoids l [(0, n)]) :
    Seat p H sp g tab d depth I start first l (cost + more) input heap := by
  have wide : GoEffect p writerAssert H sp (area sp d) more m heap :=
    effect.mono fun x mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, .head _, .refl _⟩
      exact ⟨_, .tail _ (.head _), 0, (BitVec.add_zero _).symm, by dsimp only; omega⟩
  exact {
    frame := h.frame.after wide fun x mem y inside => by
      simp only [area, List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl | rfl
      · exact h.sink.apart x mem
      · simpa [word] using h.frame.spare (l := 0) (n := 184) (by dsimp only; omega) x mem
      exact h.frame.spare (l := 192) (n := 16) (by dsimp only; omega) x mem
    effect := h.effect.trans wide
    holds := fun x mem => (effect.read (h.frame.slot (avoid x mem).1) fun y inside => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · exact h.apart (avoid x mem).1
      simpa [word] using h.frame.clear (l := 0) (n := n)
        ((avoid x mem).2 (0, n) (List.mem_singleton_self _)).2 (avoid x mem).1
        (by dsimp only; omega)).trans (h.holds x mem)
    sink := ⟨h.sink.toGoOwned.after effect.grown, h.sink.aligned, stream⟩
    table := effect.tables _ h.table
    cached := effect.cached h.cached }

/-- The serializer continues after each write. -/
theorem Seat.write (h : Seat p H sp g tab d depth I start first l cost msg m)
    (calls : ShaCalls p lib H e fee) (deep : 8 + e ≤ depth)
    (code : Linked p I start (btcdAMD64ShaWriteBase, btcdAMD64ShaWrite))
    (at_ : Enters btcdAMD64ShaWriteBase back sp g m u) (args : Sends d src input.length cap u)
    (canonical : back.toNat < 2 ^ 47) (enough : input.length ≤ cap ∧ cap < 2 ^ 63)
    (source : Source p H ⟨sp, depth, 208⟩ m src input.length)
    (apart : DisjointRead d 120 src input.length)
    (bytes : ShaReply.argument m src (word input.length) = input)
    (short : msg.length + input.length < 2 ^ 61) (avoid : Avoids l [(0, 32)])
    (next : ∀ t, Runs back sp g t →
      GoEffect p writerAssert H sp [(d, 120), (sp, 32)] 0 m t.mem →
      Seat p H sp g tab d depth I start first l cost (msg ++ input) t.mem → Served p lib post t) :
    Served p lib post u := by
  obtain ⟨a0, a1, a2, a3⟩ := args
  have some' : 8 ≤ depth := by omega
  refine (calls.write I start msg input u (at_.enter h.frame code deep (by decide) canonical)
    (by rw [a0]; exact at_.sink h.frame deep (by decide) h.sink) short a2 (by omega)
    (by rw [a1]; exact at_.source h.frame deep (by decide) source)
    (by rw [a0, a1]; exact .single apart) (by
      have fits : (word input.length).toNat = input.length := by
        rw [word, BitVec.toNat_ofNat]
        omega
      rw [a1, a2, at_.argument h.frame some' (by rw [fits]; exact source.2.1)]
      exact bytes)).run fun t ⟨back', stream, effect⟩ => ?_
  rw [a0] at stream
  have effect := at_.effect (qs := [(d, 120), (sp, 32)]) h.frame some' effect fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inr ⟨_, .head _, by rw [a0]; exact .refl _⟩
    exact .inr ⟨_, .tail _ (.head _), by rw [at_.up]; exact .refl _⟩
  exact next t (at_.back back') effect (h.sent effect stream (by decide) avoid)

/-- The serializer continues after each allocation. -/
theorem Seat.make (h : Seat p H sp g tab d depth I start first l cost msg m) (k : GoType)
    (makes : GoType.Makes p lib H e) (deep : 8 + e ≤ depth)
    (code : Linked p I start (btcdAMD64NewObjectBase, btcdAMD64NewObject))
    (type : Constant p I start (k.base, k.image))
    (at_ : Enters btcdAMD64NewObjectBase back sp g m u) (arg : u.regs 0 = k.base)
    (canonical : back.toNat < 2 ^ 47) (room : cost + H.charge k.size ≤ H.room first)
    (avoid : Avoids l [(0, 8)])
    (next : ∀ t o, Runs back sp g t → t.regs 0 = o →
    GoOwned p H ⟨sp, depth, 208⟩ I o k.size t.mem →
      (∀ i, i < k.size → ¬H.live m (o + word i)) →
      (∀ i, i < k.size → ¬H.live first (o + word i)) →
      (∀ i, i < k.size → t.mem (o + word i) = 0) →
      GoEffect p writerAssert H sp [(sp, 8)] (H.charge k.size) m t.mem →
      Seat p H sp g tab d depth I start first l (cost + H.charge k.size) msg t.mem →
      Served p lib post t) :
    Served p lib post u := by
  have some' : 8 ≤ depth := by omega
  have hidden := at_.hidden h.frame some'
  have left := h.effect.grown.room
  have same := hidden.grown.room
  refine (makes k I start u (at_.enter h.frame code deep (by decide) canonical) arg
    (by rw [at_.2]; exact type.now (h.frame.push some')) type.1
    (by omega)).run fun t ⟨back', _, read, write, free, live, zero, effect⟩ => ?_
  have effect := at_.effect (qs := [(sp, 8)]) h.frame some' effect fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact .inr ⟨_, .head _, by rw [at_.up]; exact .refl _⟩
  have free' : ∀ i, i < k.size → ¬H.live m (t.regs 0 + word i) := fun i hi old =>
    free i hi (hidden.grown.live _ old)
  refine next t _ (at_.back back') rfl
    (.fresh (at_.frame h.frame some') read write
      free live) free'
    (fun i hi old => free' i hi (h.effect.grown.live _ old)) zero effect ?_
  exact h.local (rs := [(0, 8)]) (by simpa [word] using effect) avoid (by decide)

/-- A block of the serializer starts with its code in place. -/
theorem block {pc : Word} {s : State}
    (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (at_ : Runs pc sp g s)
    (run : ∀ f fs, BtcLean.Impl.Btcd.RiscV.Text.Mapped here btcdAMD64WitnessSignatureHashFunc s.mem
    →
      UserSpan p.executable here btcdAMD64WitnessSignatureHashFunc.size →
      CheckedArrives p ⟨pc, s.regs, f, s.mem, fs⟩ post) : CheckedArrives p s post :=
  from_pc at_.pc (run _ _ (code.now h.frame) code.1)

/-- A 32-bit register keeps the value of a 32-bit load. -/
theorem load32 (m : Memory) (a : Word) :
    ((readLE m a 4).truncate 32).zeroExtend 64 = readLE m a 4 := by
  simp only [readLE]
  bv_decide

/-- The low five bits fit into a 32-bit register. -/
theorem low5 (x : Word) :
    ((x &&& 31).truncate 32).zeroExtend 64 = x &&& 31 := by bv_decide

/-- The low five bits with the lowest bit set fit into a 32-bit register. -/
theorem low5_bit (x : Word) :
    ((x &&& 31 ||| 1).truncate 32).zeroExtend 64 = x &&& 31 ||| 1 := by bv_decide

end BtcLean.Impl.ISA.X86.Segwit
