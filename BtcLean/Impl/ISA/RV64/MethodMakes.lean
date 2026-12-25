import BtcLean.Impl.ISA.HandlerStage
import BtcLean.Impl.ISA.RV64.GoType
import BtcLean.Impl.ISA.RV64.MethodCall

/-!
  # A new object in a function of the script stack on RV64

  An opcode that pushes a Boolean value allocates one byte and stores the value
  there. The runtime finds the memory, and the function then owns it.

  Checked claims:
  * After a call of runtime.newobject the function owns a new object, and its
    frame keeps the known words.
  * Stores to that object keep the known words, and the caller sees no change of
    memory that it uses.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {sp g ret o : Word}
  {depth d cost n : Nat} {I : Word → Prop} {start first m out : Memory} {l : Fields} {k : GoType}
  {u : State} {post : State → Prop}

/-- The function calls the allocator through its trampoline at the state `u` and
continues with a new object. -/
theorem Kept.make (makes : GoType.Makes p lib H d)
    (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdRV64NewObjectTrampolineBase ret sp g m u)
    (jump : Linked p I start (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline))
    (text : Linked p I start (btcdRV64NewObjectBase, btcdRV64NewObject)) (deep : d ≤ depth)
    (even : ret &&& ~~~1 = ret) (desc : Constant p I start (k.base, k.image))
    (type : u.regs 10 = k.base) (room : cost + H.charge k.size ≤ H.room first)
    (avoid : Avoid l [(8, 8)] L.top) (fits : 16 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t →
      Kept p H L sp g depth I start first l (cost + H.charge k.size) t.mem →
      GoOwned p H ⟨sp, depth, L.top⟩ I (t.regs 10) k.size t.mem →
      (∀ i < k.size, ¬H.live m (t.regs 10 + word i)) → Served p lib post t) :
    Served p lib post u := by
  have same := GoType.jump (r := u.regs) (jump.now h.frame) jump.1
  rw [← at_.mem] at same
  refine .block (from_pc at_.run.pc same) fun v ⟨pc, r1, r2, r27, r10, mem⟩ => ?_
  replace at_ : Enters btcdRV64NewObjectBase ret sp g m v :=
    ⟨⟨pc, r2.trans at_.run.stack, r27.trans at_.run.thread⟩, r1.trans at_.link, mem.trans at_.mem⟩
  refine (makes k I start v
    (at_.enter h.frame text deep (by unfold Layout.top; omega) even) (r10.trans type)
    (by rw [at_.mem]; exact desc.now h.frame) desc.1 (by
      have := h.effect.grown.room
      rw [at_.mem]
      omega)).run fun t ⟨back, lined, read, write, free, live, zero, effect⟩ => ?_
  have kept := h.called at_ effect.spent avoid fits
  rw [at_.mem] at free
  exact next t (at_.back back) kept (.fresh h.frame read write free live) free

/-- The function fills an object that nobody used at its entry. -/
theorem Kept.fill (h : Kept p H L sp g depth I start first l cost m)
    (own : GoOwned p H ⟨sp, depth, L.top⟩ I o n m) (free : ∀ i < n, ¬H.live first (o + word i))
    (writes : Changes [(o, n)] m out) : Kept p H L sp g depth I start first l cost out := by
  have e := own.spend writes
  exact {
    frame := e.frame h.frame fun x mine q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact own.apart x mine
    effect := h.effect.fill free writes
    holds := fun q mem => (e.read (h.frame.slot (h.inside q mem)) fun r one => by
      obtain rfl := List.mem_singleton.mp one
      exact (own.frame h.frame (h.inside q mem)).flip).trans (h.holds q mem)
    inside := h.inside }

end BtcLean.Impl.ISA.RV64.Method
