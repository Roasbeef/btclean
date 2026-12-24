import BtcLean.Impl.ISA.RV64.DeletionState

/-!
  # Appending bytes to a Go slice with the RV64 byte move

  Compiled Go code appends to a slice with room by one move to the first free
  byte. This module states that step once for any source, buffer and frame.

  Checked claims:
  * A run from the linked move continues at the return link with the buffer
    extended by the source bytes and all other memory unchanged.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)

variable {p : Permissions} {lib : Library} {s : State} {dst src link : Word}
  {out chunk : List UInt8} {size : Nat} {post : State → Prop}

/-- One move of source bytes to the end of the output. -/
theorem Moves.append (moves : Moves p lib)
    (jump : Mapped btcdRV64MemmoveTrampolineBase btcdRV64MemmoveTrampoline s.mem)
    (ex : TextAccess p btcdRV64MemmoveTrampolineBase btcdRV64MemmoveTrampoline.size)
    (body : Mapped btcdRV64MemmoveBase btcdRV64Memmove s.mem)
    (pc : s.pc = btcdRV64MemmoveTrampolineBase) (back : s.regs 1 = link)
    (even : link &&& ~~~1 = link) (dstAt : s.regs 10 = dst + word out.length)
    (srcAt : s.regs 11 = src) (sizeAt : s.regs 12 = word chunk.length)
    (room : out.length + chunk.length ≤ size) (small : size < 2 ^ 63)
    (read : Span p.readable src chunk.length) (write : Span p.writable dst size)
    (bytes : ∀ i (hi : i < chunk.length), s.mem (src + word i) = chunk[i].toBitVec)
    (stored : Stored dst out s.mem)
    (next : ∀ t, t.pc = link → t.regs 2 = s.regs 2 → t.regs 27 = s.regs 27 →
      Changes [(dst, size)] s.mem t.mem → Stored dst (out ++ chunk) t.mem → Served p lib post t) :
    Served p lib post s := by
  have entry := Execute.patternMoveJump (r := s.regs) jump ex
  rw [← pc] at entry
  refine .block entry fun w ⟨start, l, sp, g, dest, fromAt, n, same⟩ => ?_
  have count : (w.regs 12).toNat = chunk.length := by
    rw [n, sizeAt, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have call : MoveCall p w :=
    { pc := start
      loaded := by rw [same]; exact body
      even := by rw [l, back]; exact even
      read := by rw [count, fromAt, srcAt]; exact read
      write := by rw [count, dest, dstAt]; exact write.field _ _ room }
  refine moves.run call fun t reply => ?_
  refine next t (reply.pc.trans (l.trans back)) (reply.stack.trans sp) (reply.thread.trans g)
    ?_ ?_
  · rw [reply.mem, dest, dstAt, same]
    have moved := LegacyBuffer.move_frame s.mem (dst + word out.length) (w.regs 11) (w.regs 12)
    rw [count] at moved
    exact Changes.framed (fun a k gap => moved a k (gap.storeField _ _ room))
      (List.mem_singleton_self _)
  · rw [reply.mem, dest, dstAt]
    refine LegacyBuffer.move_append (by rw [same]; exact stored) ?_ count (by omega)
    intro k hk
    rw [fromAt, srcAt, same]
    exact bytes k hk

end BtcLean.Impl.ISA.RV64
