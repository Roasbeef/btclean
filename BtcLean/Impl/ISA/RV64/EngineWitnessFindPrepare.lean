import BtcLean.Impl.ISA.RV64.EngineWitnessFindWrites
import BtcLean.Impl.ISA.RV64.EngineWitnessFindAppend

/-!
  # From the RV64 cursor check to the retained interval copy

  Checked claims:
  * The live slice permits the requested append without growth.
  * The five stores and call preserve the previous output bytes and pass
    the exact measured interval to the linked trampoline.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f g c e : State} {idx len : Nat}

variable {output : List UInt8} {changed : Bool}

variable {cut : Nat} {link : Word}

/-- The live cursors and output length determine the three arguments
with capacity tested before updating the header. -/
theorem FindAt.prepare (state : FindAt h bytes idx cut output changed s) :
    ∃ u, CheckedTrace permissions s u ∧ u.pc = btcdRV64MemmoveTrampolineBase ∧
      u.regs 1 = btcdRV64FindAndDeleteBase + 212 ∧ u.regs 2 = findSP ∧
      u.regs 27 = 0x6000 ∧ u.regs 10 = deletionPtr + word output.length ∧
      u.regs 11 = 0x9000 + word (if cut < 25 then cut else 0) ∧
      u.regs 12 = word (idx - cut) ∧
      u.mem = findSpills s.mem idx (output ++ findChunk h cut idx).length changed := by
  have bound : idx ≤ 25 := by have := state.cursor; simp at this; omega
  obtain ⟨cursor, pos, cap, lenAt, bit, ptr⟩ := state.args
  have code := state.view.code 4 rfl
  have safe : DisjointRead findSP 120 btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size :=
    separate (by decide) (by decide +kernel) (by decide +kernel)
  have write : Span permissions.writable findSP 120 := writable (by decide) (by decide)
  obtain ⟨v, step, pc, sp, g, room, len, buffer, src, count, sum, saved⟩ :=
    findRoom code.1 code.2.1 safe write (readable (by decide)) (by decide)
      state.caller.1 cursor pos cap lenAt bit state.view.slots.2.2.2.2.1 state.view.before
      state.room.1 state.room.2 bound
  rw [← state.pc] at step
  have first : Framed s.mem v.mem (findSP + 8) 112 := by
    rw [saved, findBefore, show findSP + 55#64 = findSP + 8 + 47 by decide,
      show findSP + 80 = findSP + 8 + 72 by decide]
    iterate 2 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  have next := (state.view.after (.locals first)).code 4 rfl
  obtain ⟨u, path, dest, link, top, thread, outputPtr, bytesPtr, n, stores⟩ :=
    findEmit next.1 next.2.1 safe write (by decide) sp room len (buffer.trans ptr) sum
  rw [← pc] at path
  refine ⟨u, step.trans path, dest, link, top, thread.trans (g.trans state.caller.2),
    outputPtr, bytesPtr.trans src, n.trans count, ?_⟩
  rw [stores, saved, List.length_append, findChunk_length state.view.size bound]
  rfl

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
