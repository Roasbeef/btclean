import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.RV64.Chain.StreamLibrary
import BtcLean.Impl.ISA.X86.Chain.FormatLibrary

/-!
  # The string streams that Core uses on x86-64

  The compiler has inlined `tinyformat::format` into `ContextualCheckBlock` for the message about
  a heavy block. This function creates a `std::ostringstream` on its own stack, prints into it,
  reads its text and destroys it. The four functions belong to the C++ library or use its
  streams, so they stay outside the proof, as on RV64. The contract promises a string and says
  nothing about its text, because validation never reads it.

  Checked claims:
  * `streamLibrary_live`: for the trivial fact, the contract has a reply for every admitted call.
  * `leads_stream`: the effect of a call.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since StreamCall StreamModel Streaming StringAt Unused
  empty_string plainStream)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {M : StreamModel (user p)}
  {m heap : Memory} {r : Nat → Word} {f : Flags} {fs a : Word} {bs T : List (Word × Nat)} {c : Nat}

/-- The linked address. -/
abbrev streamBase : StreamCall → Word
  | .create => 0xb7a680#64
  | .print => 0x16c020#64
  | .text => 0xbb7000#64
  | .destroy => 0xb76f20#64

/-- The stack that a function may use. -/
abbrev streamStack (r : Nat → Word) : Word × Nat := (r 4 - 16384#64, 16384)

/-- The arguments. RDI is the stream, except for `str`: this function takes the place of the
result in RDI and the buffer in RSI, which is behind the first word of the stream.
`formatImpl` takes the format in RSI and a list with one argument in RDX and ECX. This argument
is the name of the function with the two functions that print such a name. -/
def StreamArguments (p : Permissions) (H : Heap (UserData p)) (M : StreamModel (user p))
    (r : Nat → Word) (m : Memory) : StreamCall → Prop
  | .create => Owned (reads p) (writes p) 8 (r 7, 376) ∧ H.Owned m (r 7) 376 ∧
      Apart (streamStack r) (r 7, 376)
  | .print => Streaming (user p) H M (r 7) [] m ∧ Apart (streamStack r) (r 7, 376) ∧
      (r 6 = 0xc1751a#64 ∧ Literals p coreAMD64BodyTextsBase coreAMD64BodyTexts m) ∧
      (Shown (reads p) 8 (r 2, 24) ∧ readLE m (r 2) 8 = 0xc17505#64 ∧
        readLE m (r 2 + 8#64) 8 = 0x220720#64 ∧ readLE m (r 2 + 16#64) 8 = 0x709ea#64) ∧
      r 1 = 1#64 ∧ ∃ k, H.room m (k + 4)
  | .text => (∃ a bs, r 6 = a + 8#64 ∧ Streaming (user p) H M a bs m ∧
        Apart (streamStack r) (a, 376) ∧ Apart (r 7, 32) (a, 376)) ∧
      Owned (reads p) (writes p) 8 (r 7, 32) ∧ H.Owned m (r 7) 32 ∧
      Apart (streamStack r) (r 7, 32) ∧ ∃ k, H.room m (k + 4)
  | .destroy => (∃ bs, Streaming (user p) H M (r 7) bs m) ∧ Apart (streamStack r) (r 7, 376)

/-- The effect. The constructor makes no request, because a new stream has no block. The
destructor returns the blocks of the stream. -/
def StreamEffect (p : Permissions) (H : Heap (UserData p)) (M : StreamModel (user p))
    (r : Nat → Word) (m heap : Memory) : StreamCall → Prop
  | .create => Since H [] [(r 7, 376), streamStack r] 0 m heap ∧
      Streaming (user p) H M (r 7) [] heap
  | .print => Since H [] [(r 7, 376), streamStack r] 4 m heap ∧
      ∃ bs, Streaming (user p) H M (r 7) bs heap ∧ ∀ q ∈ bs, Unused H m q
  | .text => Since H [] [(r 7, 32), streamStack r] 4 m heap ∧
      ∃ n cs, n + 1 ≤ 57344 ∧ StringAt (user p) H (r 7) n cs heap ∧ ∀ q ∈ cs, Unused H m q
  | .destroy => ∀ bs, Streaming (user p) H M (r 7) bs m →
      Since H bs [(r 7, 376), streamStack r] 0 m heap

/-- The contract. Each function may use 16 KiB of the stack. -/
def streamLibrary (H : Heap (UserData p)) (M : StreamModel (user p)) : Library where
  ready s := ∃ c : StreamCall, s.pc = streamBase c ∧ SysVEntry p 16384 s ∧
    H.Owned s.mem (s.regs 4 - 16384#64) 16384 ∧ StreamArguments p H M s.regs s.mem c
  reply s t := CoreSha.Back s t ∧
    ∀ c : StreamCall, s.pc = streamBase c → StreamEffect p H M s.regs s.mem t.mem c

/-- The address tells which function it is. -/
theorem streamBase_inj {c d : StreamCall} (h : streamBase c = streamBase d) : c = d := by
  cases c <;> cases d <;> first | rfl | exact absurd h (by decide)

/-- Every admitted call has a reply, if the library needs to know nothing about a stream. -/
theorem streamLibrary_live (H : Heap (UserData p)) (s : State)
    (h : (streamLibrary H (plainStream (user p))).ready s) :
    ∃ t, (streamLibrary H (plainStream (user p))).reply s t := by
  obtain ⟨c, pc, _, _, args⟩ := h
  have only (heap : Memory) (effect : StreamEffect p H (plainStream (user p)) s.regs s.mem heap c) :
      ∃ t, (streamLibrary H (plainStream (user p))).reply s t :=
    ⟨answer s 0#64 heap, answer_back .., fun d eq =>
      streamBase_inj (pc.symm.trans eq) ▸ effect⟩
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
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 16392#64, 16392))
    (top : Shown (reads p) 8 (r 4, 8)) (stackTaken : H.Owned m (r 4 - 16384#64) 16384)
    (args : StreamArguments p H M r m k) :
    Leads p lib ⟨streamBase k, r, f, m, fs⟩ fun t =>
      CoreSha.Back ⟨streamBase k, r, f, m, fs⟩ t ∧ StreamEffect p H M r m t.mem k := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨streamBase k, r, f, m, fs⟩
    ⟨k, rfl, wide_entry link df stack top _, stackTaken, args⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  exact ⟨back, effect k rfl⟩

end BtcLean.Impl.ISA.X86.Chain
