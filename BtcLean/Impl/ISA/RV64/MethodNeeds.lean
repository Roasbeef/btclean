import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.Spend.Box
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.RV64.GoBox
import BtcLean.Impl.ISA.RV64.MethodCopy

/-!
  # What btcd's stack methods need on RV64

  Every stack method ends in nipN or in a push. nipN calls the runtime to move
  slice records and to allocate a script error. This module collects the linked
  code and the runtime contracts for that, and it names the error that the
  methods return for a stack that is too short.

  Checked claims:
  * The runtime turns an error in the frame into a new object, and the frame
    keeps its known words.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend (ErrorAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- What a routine needs to return a script error. -/
structure ErrorNeeds (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The code that converts an error. -/
  box : Linked p I start (btcdRV64ConvTBase, btcdRV64ConvT)
  /-- The trampoline to it. -/
  boxJump : Linked p I start (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline)
  /-- The library serves the conversion. -/
  boxes : Boxes p lib H
  /-- The descriptor of the script error. -/
  type : Constant p I start (btcdRV64ScriptErrorTypeBase, btcdRV64ScriptErrorType)

/-- The linked code that removes a stack item, and the contracts of the
runtime. -/
structure StackNeeds (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The code of nipN. -/
  nip : Linked p I start (btcdRV64NipNBase, btcdRV64NipN)
  /-- The runtime copies slice records. -/
  slices : SliceCopy.Needs p lib I start
  /-- The routine can return an error. -/
  errors : ErrorNeeds p lib H I start

/-- A script error in an object that was allocated between two memories. The
error consists of a code and a message. -/
structure NewError (p : Permissions) (H : GoHeap) (value code ptr len : Word) (m heap : Memory) :
    Prop where
  /-- The object is aligned and can be read. -/
  read : value.toNat % 8 = 0 ∧ Span p.readable value 24
  /-- It was free. -/
  free : ∀ i, i < 24 → ¬H.live m (value + word i)
  /-- It is now in use. -/
  live : ∀ i, i < 24 → H.live heap (value + word i)
  /-- It holds the error. -/
  error : ErrorAt heap value code ptr len

/-- The two words of an error interface name a new script error. Its code is
that of an invalid stack operation. -/
def StackFault (p : Permissions) (H : GoHeap) (table value : Word) (m heap : Memory) : Prop :=
  table = btcdRV64ErrorITabBase ∧ ∃ ptr len, NewError p H value (word 28) ptr len m heap

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g ret code ptr len table value : Word} {depth cost off : Nat} {I : Word → Prop}
  {start first m heap : Memory} {l : Fields} {u : State} {post : State → Prop}

/-- The error is not nil. -/
theorem StackFault.ne_nil (h : StackFault p H table value m heap) : table ≠ 0 := by
  rw [h.1]
  decide

/-- The error was already new before some earlier steps. -/
theorem StackFault.before (h : StackFault p H table value m heap)
    (grown : H.Grown cost start m) : StackFault p H table value start heap := by
  obtain ⟨eq, ptr, len, new⟩ := h
  exact ⟨eq, ptr, len, { new with free := fun i hi old => new.free i hi (grown.live _ old) }⟩

/-- The routine converts a script error of its frame at the state `u` and
continues with the new object. -/
theorem Stage.box (needs : ErrorNeeds p lib H I start)
    (b : Stage p H L rs sp g depth I start first l cost m)
    (at_ : Enters btcdRV64ConvTTrampolineBase ret sp g m u) (even : ret &&& ~~~1 = ret)
    (tag : u.regs 10 = btcdRV64ScriptErrorTypeBase) (place : u.regs 11 = sp + word off)
    (inside : off + 24 ≤ L.top ∧ off % 8 = 0) (error : ErrorAt m (sp + word off) code ptr len)
    (room : cost + H.charge 24 ≤ H.room first) (avoid : Avoid l [(8, 16)] L.top)
    (fits : 24 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t →
      Stage p H L rs sp g depth I start first l (cost + H.charge 24) t.mem →
      NewError p H (t.regs 10) code ptr len first t.mem → Served p lib post t) :
    Served p lib post u := by
  have frame := b.kept.frame
  have same : CheckedArrives p u fun t => Enters btcdRV64ConvTBase ret sp g m t ∧
      ∀ i, i ≠ 31 → t.regs i = u.regs i := by
    have ex := needs.boxJump.1
    have text := needs.boxJump.now frame
    rw [← at_.mem] at text
    dsimp only at text ex
    refine from_pc at_.run.pc ?_
    rv_block text
    exact ⟨_, .refl, ⟨⟨rfl, at_.run.stack, at_.run.thread⟩, at_.link, at_.mem⟩,
      fun i ne => by simp [Btcd.RiscV.put, ne]⟩
  refine .block same fun v ⟨at_, regs⟩ => ?_
  have place' := (regs 11 (by decide)).trans place
  have value : (v.regs 11).toNat % 8 = 0 ∧ Span p.readable (v.regs 11) 24 := by
    rw [place']
    exact ⟨b.kept.lined off 8 (by omega) inside.2 (by decide) (by decide),
      frame.held.high frame.held.read inside.1⟩
  refine needs.boxes.enter {
      pc := at_.run.pc
      loaded := by rw [at_.mem]; exact needs.box.now frame
      even := by rw [at_.link]; exact even
      type := ⟨(regs 10 (by decide)).trans tag, by rw [at_.mem]; exact needs.type.now frame⟩
      read := needs.type.1
      value } (by
    have := frame.held.deep
    dsimp only at this
    rw [at_.run.stack]
    omega) (by
    have := b.effect.grown.room
    rw [at_.mem]
    omega) fun t pc reply => ?_
  have spent : GoSpent H sp ([] ++ [(sp + word 8, 16)]) (H.charge 24) m t.mem := by
    have grown := reply.grown
    have kept := reply.kept
    rw [at_.mem] at grown kept
    rw [at_.run.stack] at kept
    exact ⟨grown, fun x safe away => kept x safe (away _ (.head _))⟩
  have copied (k : Nat) (small : k + 8 ≤ 24) :
      readLE t.mem (t.regs 10 + word k) 8 = readLE m (sp + word off + word k) 8 := by
    have eq := read_copied reply.copied small
    rwa [place', at_.mem] at eq
  refine next t ⟨pc.trans at_.link, reply.stack.trans at_.run.stack,
    reply.thread.trans at_.run.thread⟩ (b.change spent nofun nofun avoid fits) {
      read := reply.read
      free := fun i hi old => reply.fresh i hi (by
        rw [at_.mem]
        exact b.effect.grown.live _ old)
      live := reply.live
      error := ⟨?_, (copied 8 (by decide)).trans error.2.1,
        (copied 16 (by decide)).trans error.2.2⟩ }
  have one := copied 0 (by decide)
  rw [show ∀ a : Word, a + word 0 = a from BitVec.add_zero,
    show ∀ a : Word, a + word 0 = a from BitVec.add_zero] at one
  exact one.trans error.1

end BtcLean.Impl.ISA.RV64.Method
