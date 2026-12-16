import BtcLean.Impl.ISA.X86.VerifyUnlockSigMove
import BtcLean.Impl.ISA.X86.EvalInsertWrite

/-!
  # The first marker occupies the old inline end

  The concrete response reloads the same insertion point and byte
  reference. The size update precedes the byte store and is disjoint
  from the builder's argument.

  Checked claims:
  * The checked count update and marker store reach the canary check.
  * The memory is the exact pair of writes over the saved frame.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

/-- The two stores use the incoming marker's original value. -/
def inserted (z : State) : Memory :=
  placed (shifted z.mem insertSP z.regs z.fsBase) (helperSP + 80) (z.regs 2) 0

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked move, its reply and the two stores leave five words
ready to restore and R15 unchanged. -/
theorem SignatureInsert.store
    (h : SignatureInsert hash signature key array ptr address v u entry s t z)
    (path : CheckedTrace permissions z stub) (st : AtShift insertSP 0 z stub)
    (reply : EmptyShift stub back) :
    ∃ done, CheckedTrace permissions back done ∧
      done.pc = coreAMD64PrevectorInsertBase + 85 ∧ done.fsBase = z.fsBase ∧
      done.mem = inserted z ∧ done.regs 4 = insertSP ∧ done.regs 15 = z.regs 15 := by
  obtain ⟨_, ex, dst, _, read, write, byte, _⟩ := h.arguments
  obtain ⟨pc, top, fs, kept, _⟩ := reply.moved.1
  have code := Eval.preserve path h.image ex
  have count : readLE back.mem (z.regs 7 + 28) 4 = word 0 := by
    rw [reply.mem, AtShift.frame st _ _ (by
      rw [dst]; exact separate (by decide) (by decide) (by decide))]
    exact h.empty
  have apart : DisjointRead (z.regs 7 + 28) 4 (z.regs 2) 1 := by
    rw [dst, h.called.args.2.2, markerOffset]
    split_ifs <;> exact separate (by decide) (by decide) (by decide)
  obtain ⟨_, done, run, stop, seg, heap, sp', last⟩ :=
    place (fs := back.fsBase) (f := back.flags) (n := 0)
      (r := back.regs) (m := back.mem) (by rw [reply.mem]; exact code) ex
      ((kept 5 (by decide)).trans st.script) ((kept 13 (by decide)).trans st.pos)
      ((kept 14 (by decide)).trans st.ref) (by decide) count
      (read.field 28 4 (by decide)) write byte apart
  have here : back.pc = coreAMD64PrevectorInsertBase + 73 := pc.trans reply.saved
  rw [← here] at run
  refine ⟨done, run, stop, seg.trans (fs.trans st.tls), ?_, sp'.trans (top.trans ?_),
    last.trans ((kept 15 (by decide)).trans st.keep)⟩
  · rw [heap, reply.mem, st.mem, dst]
    rfl
  change stub.regs 4 + 8 = insertSP
  rw [st.rsp, BitVec.sub_add_cancel]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
