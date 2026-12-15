import BtcLean.Impl.ISA.RV64.EngineWitnessCloneInput
import BtcLean.Impl.ISA.RV64.ExecuteCloneAfter

/-!
  # The output array request after the input loop

  Checked claims:
  * At an exhausted input cursor, the original output count reaches the
    fourth call as both length and capacity.
  * The response extends the three earlier allocations by exactly the
    output row storage. No permissions change when that count is zero.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

variable {z : State} {space : TxCopy.Buffers permissions body}

/-- The terminal test and trampoline reach the fourth runtime request.
The one new word is the actual output count. -/
structure CloneOutputs (body : TxBody) (space : TxCopy.Buffers permissions body)
    (scratch : Memory) (z a b : State) : Prop where
  /-- The previous input processing has finished before this trace. -/
  trace : CheckedTrace permissions z a
  /-- The output count is saved to a separate slot. -/
  mem : a.mem = storeLE 8 z.mem (cloneSP + 32) (word body.outputs.val.length)
  /-- A single typed request grants storage for the output records. -/
  rows : CloneReply .outputs body.outputs.val.length space.outputs scratch a b

/-- The original permissions survive the two pointer grants and input allocation. -/
theorem CloneInput.prior (space : TxCopy.Buffers permissions body) :
    permissions.Within space.inputs.grant :=
  ⟨fun _ h => h, fun _ h => .inl (.inl (.inl h)), fun _ h => .inl (.inl (.inl h))⟩

/-- On an exhausted input prefix the next allocation uses the source
transaction's own output count, including the empty case. -/
theorem CloneInput.outputs (entry : CloneAt body i method ptr code t c)
    (sizes : CloneTypes c.mem)
    {offset : Nat} (done : CloneInput body i c.mem body.inputs.val.length z offset)
    (scratch : Memory) :
    ∃ a b, CloneOutputs body entry.space scratch z a b := by
  have image := entry.clone.after done.kept.kept
  have count : readLE z.mem (z.regs 5 + 40) 8 = word body.outputs.val.length := by
    have k := entry.tx.outs.2.1
    rw [entry.call.arg, BitVec.add_assoc (window 0 + 8)] at k
    rw [done.origin.1]
    exact (done.kept.1 _ _ (readable (by decide))
      (separate (by decide) (by decide) (by decide))).trans k
  obtain ⟨u, path, target, link, sp, g, kind, len, cap, stored⟩ :=
    cloneAfter (r := z.regs) image.1 image.2.1
      (separate (by decide) (by decide +kernel) (by decide +kernel))
      (writable (by decide) (by decide))
      (by rw [done.origin.1]; exact ⟨by decide, readable (by decide)⟩)
      (by decide) done.caller.1 (done.cursor.trans done.counts.1.symm)
  rw [← done.pc] at path
  rw [count] at len cap stored
  have keep : CloneFrame z.mem u.mem := by
    rw [stored]
    exact CloneFrame.stack (Framed.write (by decide) (fun _ _ _ => rfl))
      (DisjointRead.read_store (separate (by decide) (by decide) (by decide)) _ _)
  have frame := done.kept.trans keep
  obtain ⟨a, tail, call, mem⟩ := cloneJump (r := u.regs) (entry.stack.after frame.kept)
    link sp (g.trans done.caller.2) kind len cap
  rw [← target] at tail
  have current : CloneFrame c.mem a.mem := by rw [mem]; exact frame
  obtain ⟨b, reply⟩ := answerClone (site := .outputs) call (CloneInput.prior entry.space)
    entry.space.outputs entry.tx.limits.outputs (sizes.after current.kept _)
    (current.guard entry) scratch
  exact ⟨a, b, path.trans tail, mem.trans stored, reply⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
