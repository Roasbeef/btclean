import BtcLean.Impl.ISA.RV64.Chain.FormatLibrary
import BtcLean.Impl.ISA.RV64.Chain.Texts
import BtcLean.Impl.ISA.RV64.Chain.StreamLibrary.StreamCall
import BtcLean.Impl.ISA.RV64.Chain.StreamLibrary.Streaming

/-!
  # The string streams that Core uses on RV64

  The compiler has inlined `tinyformat::format` into `ContextualCheckBlock` for the message about
  a heavy block. This function creates a `std::ostringstream` on its own stack, prints into it,
  reads its text and destroys it. The four functions belong to the C++ library or use its
  streams, so they stay outside the proof. The contract promises a string and says nothing about
  its text, because validation never reads it.

  What the library stores in the object is not part of the contract. The proof takes any fact
  about the object as a parameter (`StreamModel`) and only carries it from one call to the next.

  Checked claims:
  * `streamLibrary_live`: for the trivial fact, the contract has a reply for every admitted call.
  * `leads_stream`: the effect of a call.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (AbiEntry Data)
open CoreSha (Back)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {M : StreamModel p}
  {m heap : Memory} {r : Nat → Word} {a : Word} {bs T : List (Word × Nat)} {c : Nat}

/-- The linked address. -/
abbrev StreamCall.base : StreamCall → Word
  | .create => 0x8b1f24#64
  | .print => 0x91f18#64
  | .text => 0x8dccfc#64
  | .destroy => 0x8af6b6#64

/-- The stack that a function may use. -/
abbrev streamStack (r : Nat → Word) : Word × Nat := (r 2 - 16384#64, 16384)

/-- The arguments. A0 is the stream, except for `str`: this function takes the place of the
result in A0 and the buffer in A1, which is behind the first word of the stream.
`formatImpl` takes the format in A1 and a list with one argument in A2 and A3. This argument is
the name of the function with the two functions that print such a name. -/
def StreamCall.Arguments (p : Permissions) (H : Heap (Data p)) (M : StreamModel p)
    (r : Nat → Word) (m : Memory) : StreamCall → Prop
  | .create => Owned p.readable p.writable 8 (r 10, 376) ∧ H.Owned m (r 10) 376 ∧
      Apart (streamStack r) (r 10, 376)
  | .print => Streaming p H M (r 10) [] m ∧ Apart (streamStack r) (r 10, 376) ∧
      (r 11 = 0x93bbe0#64 ∧ Constant p coreRV64ContextTextsBase coreRV64ContextTexts m) ∧
      (Shown p.readable 8 (r 12, 24) ∧ readLE m (r 12) 8 = 0x93bbc8#64 ∧
        readLE m (r 12 + 8#64) 8 = 0x12d25c#64 ∧ readLE m (r 12 + 16#64) 8 = 0x6240e#64) ∧
      r 13 = 1#64 ∧ ∃ k, H.room m (k + 4)
  | .text => (∃ a bs, r 11 = a + 8#64 ∧ Streaming p H M a bs m ∧ Apart (streamStack r) (a, 376) ∧
        Apart (r 10, 32) (a, 376)) ∧
      Owned p.readable p.writable 8 (r 10, 32) ∧ H.Owned m (r 10) 32 ∧
      Apart (streamStack r) (r 10, 32) ∧ ∃ k, H.room m (k + 4)
  | .destroy => (∃ bs, Streaming p H M (r 10) bs m) ∧ Apart (streamStack r) (r 10, 376)

/-- The effect. The constructor makes no request, because a new stream has no block. The
destructor returns the blocks of the stream. -/
def StreamCall.Effect (p : Permissions) (H : Heap (Data p)) (M : StreamModel p)
    (r : Nat → Word) (m heap : Memory) : StreamCall → Prop
  | .create => Since H [] [(r 10, 376), streamStack r] 0 m heap ∧ Streaming p H M (r 10) [] heap
  | .print => Since H [] [(r 10, 376), streamStack r] 4 m heap ∧
      ∃ bs, Streaming p H M (r 10) bs heap ∧ ∀ q ∈ bs, Unused H m q
  | .text => Since H [] [(r 10, 32), streamStack r] 4 m heap ∧
      ∃ n cs, n + 1 ≤ 57344 ∧ StringAt p H (r 10) n cs heap ∧ ∀ q ∈ cs, Unused H m q
  | .destroy => ∀ bs, Streaming p H M (r 10) bs m →
      Since H bs [(r 10, 376), streamStack r] 0 m heap

/-- The contract. Each function may use 16 KiB of the stack. -/
def streamLibrary (H : Heap (Data p)) (M : StreamModel p) : Library where
  ready s := ∃ c : StreamCall, s.pc = c.base ∧ AbiEntry p 16384 s ∧
    H.Owned s.mem (s.regs 2 - 16384#64) 16384 ∧ c.Arguments p H M s.regs s.mem
  reply s t := Back s t ∧ ∀ c : StreamCall, s.pc = c.base → c.Effect p H M s.regs s.mem t.mem

/-- A stream without blocks about which nothing is known. -/
def plainStream (p : Permissions) : StreamModel p := ⟨fun _ bs _ => bs = [], fun h _ _ _ => h⟩

/-- The address tells which function it is. -/
theorem StreamCall.base_inj {c d : StreamCall} (h : c.base = d.base) : c = d := by
  cases c <;> cases d <;> first | rfl | exact absurd h (by decide)

/-- Every admitted call has a reply, if the library needs to know nothing about a stream. -/
theorem streamLibrary_live (H : Heap (Data p)) (s : State)
    (h : (streamLibrary H (plainStream p)).ready s) :
    ∃ t, (streamLibrary H (plainStream p)).reply s t := by
  obtain ⟨c, pc, _, _, args⟩ := h
  have only (heap : Memory) (effect : c.Effect p H (plainStream p) s.regs s.mem heap) :
      ∃ t, (streamLibrary H (plainStream p)).reply s t :=
    ⟨⟨s.regs 1, s.regs, heap⟩, ⟨rfl, rfl, fun _ _ => rfl⟩, fun d eq =>
      StreamCall.base_inj (pc.symm.trans eq) ▸ effect⟩
  cases c with
  | create =>
    obtain ⟨object, taken, _⟩ := args
    exact only s.mem ⟨.refl, object, taken, by simp, by simp, rfl⟩
  | print =>
    exact only s.mem ⟨Since.refl.less (by decide), [], args.1, by simp⟩
  | text =>
    obtain ⟨heap, step, string⟩ := empty_string args.2.2.1
    exact only heap ⟨(step.parts (by simpa using .inl .refl)).less (by decide), 0, [], by decide,
      string, by simp⟩
  | destroy =>
    refine only s.mem fun bs stream => ?_
    rw [show bs = [] from stream.state]
    exact .refl

/-- A call of one of the functions. -/
theorem leads_stream (k : StreamCall) (cover : lib.Covers (streamLibrary H M))
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (streamStack r))
    (stackTaken : H.Owned m (r 2 - 16384#64) 16384) (args : k.Arguments p H M r m) :
    Leads p lib ⟨k.base, r, m⟩ fun t => Back ⟨k.base, r, m⟩ t ∧ k.Effect p H M r m t.mem := by
  have entry : AbiEntry p 16384 ⟨k.base, r, m⟩ := by
    refine ⟨?_, link, stack.read, stack.write⟩
    have := stack.aligned
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this ⊢
    omega
  obtain ⟨ready, live, allowed⟩ := cover ⟨k.base, r, m⟩ ⟨k, rfl, entry, stackTaken, args⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  exact ⟨back, effect k rfl⟩

end BtcLean.Impl.ISA.RV64.Chain
