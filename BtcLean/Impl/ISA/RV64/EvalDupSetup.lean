import BtcLean.Impl.ISA.RV64.EvalDupPath
import BtcLean.Impl.ISA.RV64.EvalDupEntry
import BtcLean.Impl.ISA.RV64.EvalSplitRead

/-!
  # The OP_DUP source at RV64 handler entry

  The second interpreter reads its opcode without allocating a data
  vector. The occupied stack and its payload cross the reader and
  the dispatch unchanged.

  Checked claims:
  * One inherited item supplies all stack and payload reads of the
    temporary copy at the actual handler entry.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (Held)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages

variable {live : Word → Prop} {response : State → Option State}
  {bias fn finish limit : Word} {s t u : State} {bytes : List UInt8}

open Payload.Sequence (Context Inherited protect protectSpan retain)
open StackItems (withItems withRegion)
variable {data stop guard canary : Word}

/-- The one inherited item supplies the source slot and all payload
bytes when dispatch reaches the linked OP_DUP handler. -/
theorem temporaryAt
    (ctx : Context p live m r bias fn sp guard canary data stop [0x76])
    (prior : Inherited p live m r [(buf, bytes)] slot 1)
    (path : CheckedTrace p ⟨bias + coreRV64EvalScriptBase, r, m⟩ t)
    (regs : Live r sp t.regs) (frame : AfterRead r m t.mem sp) :
    Temporary p (protect live [(buf, bytes)] slot 1) (bias + coreRV64EvalScriptBase)
      t.regs t.mem slot buf bytes := by
  have entries := prior.afterRead ctx.copy frame (out := t.mem) (fun _ _ _ => rfl)
  obtain ⟨contents, owned, slots⟩ := entries.contents
  have member : (buf, bytes) ∈ [(buf, bytes)] := by simp
  have payload := owned.fresh member
  have head : Output.Holds t.mem slot buf (buf + word bytes.length) bytes := by
    simpa [word] using contents 0 (by simp)
  have ready := ctx.prog.ready
  have copy := ctx.copy.copy
  have stack := copy.stackVec
  have top := regs.1
  have dst := regs.2.2.2.1
  have alloc := path.mapped copy.alloc.mapped copy.entry.2
  have entry := copy.entry
  rw [BitVec.add_assoc (bias + coreRV64EvalScriptBase)] at alloc entry
  refine ⟨path.mapped ready.text ready.exec.2, ready.exec, protectSpan ctx.copy.reserved.image,
    alloc, entry, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, StackItems.regionSpan _ slots.2.1.1,
    slots.1.2.1, ?_, ?_, head, ?_, payload.1.2.1, ?_⟩
  all_goals try simp only [top, dst]
  · exact protectSpan ctx.env.caller
  · exact ctx.prog.write
  · exact Payload.callerAligned ctx.env.aligned
  · exact protectSpan stack.1
  · exact stack.2.1
  · exact stack.2.2.2.1
  · exact ctx.copy.reserved.away.flip
  · exact entries.header
  · have := slots.2.2.1
    omega
  · exact (slots.apart (StackItems.prior _ ctx.env.caller)).flip
  · exact (owned.span member).mono fun _ h => .inl h
  exact (payload.apart ctx.env.caller).flip

end BtcLean.Impl.ISA.RV64.Eval.Dup
