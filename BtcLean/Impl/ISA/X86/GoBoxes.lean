import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.Spend.Box
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.X86.GoInputs
import BtcLean.Impl.ISA.X86.GoKept
import BtcLean.Impl.ISA.X86.GoNested
import BtcLean.Impl.ISA.X86.GoNew

/-!
  # The Go conversion of a script error on x86-64

  btcd returns a script error as a Go interface value. It builds the error in
  its frame and calls runtime.convT, which copies the three words to a new heap
  object. The instructions of the runtime stay outside the proof, and this
  module states what they do.

  Checked claims:
  * After the call the frame keeps the known words, and the new object holds
    the error.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend (ErrorAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A script error in an object that was allocated between two memories. The
error consists of a code and a message. -/
def NewError (p : Permissions) (H : GoHeap) (value code ptr len : Word) (m heap : Memory) : Prop :=
  value.toNat % 8 = 0 ∧ New p H value 24 m heap ∧ ErrorAt heap value code ptr len

/-- The library serves every conversion of a script error for which there is
room. -/
def Boxes (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (code ptr len : Word) (s : State),
    GoEnter p H depth 24 btcdAMD64ConvTBase btcdAMD64ConvT I start s →
    s.regs 0 = btcdAMD64ScriptErrorTypeBase →
    Mapped btcdAMD64ScriptErrorTypeBase btcdAMD64ScriptErrorType s.mem →
    Span p.readable btcdAMD64ScriptErrorTypeBase btcdAMD64ScriptErrorType.size →
    Source p H ⟨s.regs 4, depth, 24⟩ s.mem (s.regs 3) 24 →
    ErrorAt s.mem (s.regs 3) code ptr len → H.charge 24 ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ NewError p H (t.regs 0) code ptr len s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 16)] (H.charge 24) s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout}
  {sp g ret code ptr len value : Word} {depth d cost off : Nat} {I : Word → Prop}
  {start first m heap out : Memory} {l : Fields} {u : State} {post : State → Prop}

/-- The error stays in place during steps that spare it. -/
theorem NewError.before (h : NewError p H value code ptr len m heap)
    (grown : H.Grown cost start m) : NewError p H value code ptr len start heap :=
  ⟨h.1, h.2.1.before grown, h.2.2⟩

/-- The later steps of a routine keep the error that a callee returned. -/
theorem NewError.after (h : NewError p H value code ptr len m heap)
    (f : GoFrame p H ⟨sp, depth, L.top⟩ g I start m)
    (k : Kept p H L sp g depth I start heap l cost out) :
    NewError p H value code ptr len m out := by
  obtain ⟨lined, new, first, second, third⟩ := h
  have own := Source.owned (new.owned f)
  have zero := k.load own 0 8 (by decide)
  rw [BitVec.add_zero] at zero
  exact ⟨lined, new.after k.effect.grown, zero.trans first,
    (k.load own 8 8 (by decide)).trans second, (k.load own 16 8 (by decide)).trans third⟩

/-- The routine converts a script error of its frame at the state `u` and
continues with the new object. -/
theorem Kept.box (boxes : Boxes p lib H d) (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64ConvTBase ret sp g m u)
    (text : Linked p I start (btcdAMD64ConvTBase, btcdAMD64ConvT)) (deep : 8 + d ≤ depth)
    (canonical : ret.toNat < 2 ^ 47)
    (type : Constant p I start (btcdAMD64ScriptErrorTypeBase, btcdAMD64ScriptErrorType))
    (tag : u.regs 0 = btcdAMD64ScriptErrorTypeBase) (place : u.regs 3 = sp + word off)
    (away : 16 ≤ off) (inside : off + 24 ≤ L.top) (error : ErrorAt m (sp + word off) code ptr len)
    (room : cost + H.charge 24 ≤ H.room first) (avoid : Avoid l [(0, 16)] L.top)
    (fits : 16 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t →
      Kept p H L sp g depth I start first l (cost + H.charge 24) t.mem →
      NewError p H (t.regs 0) code ptr len first t.mem → Served p lib post t) :
    Served p lib post u := by
  have some' : 8 ≤ depth := by omega
  have hidden := at_.hidden h.frame some'
  have k := h.entered at_ some'
  have still (at' : Nat) (small : at' + 8 ≤ 24) :
      readLE u.mem (sp + word off + word at') 8 = readLE m (sp + word off + word at') 8 := by
    have slot := h.frame.slot (off := off + at') (k := 8) (by dsimp only; omega)
    have eq := hidden.read slot nofun
    rwa [show sp + word (off + at') = sp + word off + word at' by
      rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]] at eq
  have moved : ErrorAt u.mem (u.regs 3) code ptr len := by
    rw [place]
    refine ⟨?_, (still 8 (by decide)).trans error.2.1, (still 16 (by decide)).trans error.2.2⟩
    have first := still 0 (by decide)
    rw [show sp + word off + word 0 = sp + word off from BitVec.add_zero _] at first
    exact first.trans error.1
  refine (boxes I start code ptr len u
    (at_.enter h.frame text deep (by unfold Layout.top; omega) canonical) tag
    (type.now k.frame) type.1 (by
      rw [place]
      exact k.lot at_ deep (by omega) inside) moved (by
      have := h.effect.grown.room
      have := hidden.grown.room
      omega)).run fun t ⟨back, new, effect⟩ => ?_
  exact next t (at_.back back) (h.called at_ some' effect avoid fits)
    (new.before (h.effect.grown.trans hidden.grown))

end BtcLean.Impl.ISA.X86
