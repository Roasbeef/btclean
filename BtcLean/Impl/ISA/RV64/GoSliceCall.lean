import BtcLean.Impl.ISA.RV64.GoSlice
import BtcLean.Impl.ISA.RV64.DeletionSite

/-!
  # Reaching the Go allocation through its linked jump

  Compiled code reaches runtime.makeslice through a jump that the linker
  places close to the caller.

  Checked claims:
  * The jump leaves all registers and memory unchanged, so the reply of the
    allocation is a reply to the original call.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {s : State}
  {link : Word} {cap : Nat}

/-- A run from the linked jump continues from every return of the allocation. -/
theorem Allocates.enter (alloc : Allocates p lib H)
    (jump : Mapped btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline s.mem)
    (ex : TextAccess p btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline.size)
    (body : Mapped btcdRV64MakeSliceBase btcdRV64MakeSlice s.mem)
    (desc : Mapped btcdRV64ByteTypeBase btcdRV64ByteType s.mem)
    (read : Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size)
    (pc : s.pc = btcdRV64MakeSliceTrampolineBase) (back : s.regs 1 = link)
    (even : link &&& ~~~1 = link) (type : s.regs 10 = btcdRV64ByteTypeBase)
    (empty : s.regs 11 = 0) (size : s.regs 12 = word cap) (small : cap < 2 ^ 63)
    (room : H.charge cap ≤ H.room s.mem)
    (next : ∀ t, SliceReply p H cap s t → Served p lib post t) : Served p lib post s := by
  have run : CheckedArrives p ⟨btcdRV64MakeSliceTrampolineBase, s.regs, s.mem⟩ (fun t =>
      t.pc = btcdRV64MakeSliceBase ∧ t.regs 1 = s.regs 1 ∧ t.regs 2 = s.regs 2 ∧
      t.regs 27 = s.regs 27 ∧ t.regs 10 = s.regs 10 ∧ t.regs 11 = s.regs 11 ∧
      t.regs 12 = s.regs 12 ∧ t.mem = s.mem) := by
    rv_block jump
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← pc] at run
  refine Served.block run fun u ⟨at_, l, sp, g, a, b, d, mem⟩ => ?_
  refine alloc.run ⟨at_, by rw [mem]; exact body, by rw [l, back]; exact even,
    ⟨a.trans type, by rw [mem]; exact desc⟩, read, b.trans empty, d.trans size, small⟩
    (by rw [mem]; exact room) fun t reply => next t ?_
  have grown := reply.grown
  have fresh := reply.fresh
  have kept := reply.kept
  rw [mem] at grown fresh kept
  rw [sp] at kept
  exact ⟨reply.pc.trans l, reply.stack.trans sp, reply.thread.trans g, reply.read, reply.write,
    fresh, reply.live, grown, kept⟩

end BtcLean.Impl.ISA.RV64
