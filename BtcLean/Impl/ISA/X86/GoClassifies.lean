import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.X86.GoInputs
import BtcLean.Impl.ISA.X86.GoNew

/-!
  # The contract of errors.As for x86-64 CHECKSIG

  The instructions of errors.As stay outside the proof. This contract takes
  their place. It covers only the two kinds of errors that the verifier
  constructor returns, and neither of them wraps another error. The answer says
  whether the error is a script error. In that case the call also copies the
  error to a new object, which btcd does not read.

  Checked claims:
  * The routine that asks keeps its frame and learns the answer.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- An error that errors.As may get: a script error that can be read, or the
fixed error that reports a failed parse. -/
def KnownError (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (tag value : Word) :
    Prop :=
  (tag = btcdAMD64ErrorITabBase ∧ value.toNat % 8 = 0 ∧ Source p H a m value 24) ∨
    (tag = btcdAMD64ErrorStringITabBase ∧ value = btcdAMD64ECDSAParseErrorBase)

/-- The library serves every such call of errors.As. The call may use `depth`
bytes of stack below its return address and take `fee` from the heap. -/
def Classifies (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat)
    (I : Word → Prop) (start : Memory) : Prop :=
  ∀ s : State, GoEnter p H depth 40 btcdAMD64ErrorsAsBase btcdAMD64ErrorsAs I start s →
    KnownError p H ⟨s.regs 4, depth, 40⟩ s.mem (s.regs 0) (s.regs 3) →
    s.regs 1 = btcdAMD64ScriptErrorPointerTypeBase →
    Mapped btcdAMD64ScriptErrorPointerTypeBase btcdAMD64ScriptErrorPointerType s.mem →
    Span p.readable btcdAMD64ScriptErrorPointerTypeBase btcdAMD64ScriptErrorPointerType.size →
    GoOwned p H ⟨s.regs 4, depth, 40⟩ I (s.regs 7) 24 s.mem → fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧
      (t.regs 0).truncate 8 = (if s.regs 0 = btcdAMD64ErrorITabBase then 1 else 0 : BitVec 8) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 7, 24), (s.regs 4 + 8, 32)] fee s.mem
        t.mem) s

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {sp g ret o : Word}
  {depth d cost fee more n k : Nat} {I : Word → Prop} {start first m heap : Memory} {l : Fields}
  {u : State} {post : State → Prop}

/-- A callee fills an object that was free at the entry of the routine, and
writes the first bytes of the frame. -/
theorem Kept.filled (h : Kept p H L sp g depth I start first l cost m)
    (own : GoOwned p H ⟨sp, depth, L.top⟩ I o k m)
    (free : ∀ i, i < k → ¬H.live first (o + word i))
    (e : GoEffect p writerAssert H sp [(o, k), (sp, n)] more m heap)
    (avoid : Avoid l [(0, n)] L.top) (fits : n ≤ L.frame) :
    Kept p H L sp g depth I start first l (cost + more) heap := by
  have zero : sp + word 0 = sp := BitVec.add_zero _
  have low : 0 + n ≤ L.top := by unfold Layout.top; omega
  exact {
    frame := h.frame.after e fun y mem r one => by
      rcases List.mem_cons.mp one with rfl | one
      · exact own.apart y mem
      obtain rfl := List.mem_singleton.mp one
      have spare := h.frame.spare low y mem
      rwa [zero] at spare
    effect := h.effect.absorb free (e.mono fun r one => by
      rcases List.mem_cons.mp one with rfl | one
      · exact ⟨_, .head _, .refl _⟩
      obtain rfl := List.mem_singleton.mp one
      exact ⟨(sp, L.frame), .tail _ (.head _), 0, zero.symm, by dsimp only; omega⟩)
    holds := fun q mem => (e.read (h.frame.slot (h.inside q mem)) fun r one => by
      rcases List.mem_cons.mp one with rfl | one
      · exact (own.frame h.frame (h.inside q mem)).flip
      obtain rfl := List.mem_singleton.mp one
      have clear := h.frame.clear ((avoid q mem).2 (0, n) (.head _)).2 (h.inside q mem) low
      rwa [zero] at clear).trans (h.holds q mem)
    inside := h.inside }

/-- The routine calls errors.As at the state `u` with a new script error and
continues with the answer. -/
theorem Kept.classify (classifies : Classifies p lib H d fee I start)
    (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64ErrorsAsBase ret sp g m u)
    (text : Linked p I start (btcdAMD64ErrorsAsBase, btcdAMD64ErrorsAs)) (deep : 8 + d ≤ depth)
    (canonical : ret.toNat < 2 ^ 47)
    (desc : Constant p I start
      (btcdAMD64ScriptErrorPointerTypeBase, btcdAMD64ScriptErrorPointerType))
    (known : KnownError p H ⟨u.regs 4, d, 40⟩ u.mem (u.regs 0) (u.regs 3))
    (type : u.regs 1 = btcdAMD64ScriptErrorPointerTypeBase) (at_o : u.regs 7 = o)
    (own : GoOwned p H ⟨sp, depth, L.top⟩ I o 24 m)
    (free : ∀ i, i < 24 → ¬H.live first (o + word i)) (room : cost + fee ≤ H.room first)
    (avoid : Avoid l [(0, 32)] L.top) (fits : 32 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t →
      (t.regs 0).truncate 8 = (if u.regs 0 = btcdAMD64ErrorITabBase then 1 else 0 : BitVec 8) →
      Kept p H L sp g depth I start first l (cost + fee) t.mem → Served p lib post t) :
    Served p lib post u := by
  subst at_o
  have some' : 8 ≤ depth := by omega
  have hidden := at_.hidden h.frame some'
  refine (classifies u (at_.enter h.frame text deep (by unfold Layout.top; omega) canonical) known
    type (desc.now (at_.frame h.frame some')) desc.1
    (at_.owned h.frame deep (by unfold Layout.top; omega) own) (by
      have := h.effect.grown.room
      have := hidden.grown.room
      omega)).bind fun t ⟨back, bit, effect⟩ => ?_
  refine next t (at_.back back) bit (h.filled own free ?_ avoid fits)
  refine at_.effect h.frame some' effect fun r mem => .inr ?_
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨_, .head _, .refl _⟩
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨_, .tail _ (.head _), by rw [at_.up]; exact .refl _⟩

end BtcLean.Impl.ISA.X86
