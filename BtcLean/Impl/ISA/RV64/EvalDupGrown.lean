import BtcLean.Impl.ISA.RV64.EvalDupInsert

/-!
  # The two independent RV64 stack items after OP_DUP

  Growth moves the first header into the new allocation. The
  second header points to a separate copy of the same data.

  Checked claims:
  * The stack has exactly two occupied slots in a two-slot array.
  * Both payloads retain every byte of the inherited item.
  * The temporary has its original pointer and capacity.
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

open Payload.Sequence (retainedSpan)
open StackCopy (beforeMove bothArrays afterMove)

variable {dest addr : Word} {heap : Memory}

open Payload.Sequence (Store installed retained retainedCaller)
variable {v : State}

/-- The growth return retains both items and the temporary, which
remains separate from every allocation on the main stack. -/
theorem Call.stored
    (ctx : Context p live m r bias fn sp guard canary data stop [0x76])
    (h : Call p live (bias + coreRV64EvalScriptBase) sp guard canary stop slot buf ptr
      bytes r m t)
    (pos : 0 < bytes.length)
    (slots : Heap.Fresh (beforeMove (retain live [(buf, bytes)] ptr bytes.length) slot 1)
      p.readable p.writable 0 0 dest 48)
    (fresh : Heap.Fresh (bothArrays (retain live [(buf, bytes)] ptr bytes.length) slot dest 1)
      p.readable p.writable 0 0 addr bytes.length)
    (grown : StackCopy.Grown (retain live [(buf, bytes)] ptr bytes.length)
      t.regs (sp + -112) slot dest addr 1 t.mem bytes u) :
    Store p live u.mem (r 10) [(buf, bytes), (addr, bytes)] dest 2 ptr bytes.length ∧
      Output.Header u.mem (sp + 648) ptr (ptr + word bytes.length) (ptr + word bytes.length) ∧
      Eval.Copy.Kept live sp (r 10) t.mem u.mem := by
  obtain ⟨_, _, header, top, earlier, keep⟩ := grown
  rw [h.stack] at header keep
  obtain ⟨contents, owned, old⟩ := h.inherited.contents
  obtain ⟨prior, _, temp⟩ := owned.withReader old h.fresh
  have same : Eval.Copy.Kept live sp (r 10) t.mem u.mem :=
    fun _ _ span => keep _ _ (retainedSpan span)
  refine ⟨installed (by simp) (by simp) header ?_ temp, h.item.1.after ?_, same⟩
  · have space : Heap.Fresh (retain live [(buf, bytes)] ptr bytes.length)
        p.readable p.writable 0 0 dest 48 :=
      Payload.freshPrior slots (fun _ hx => .inl hx)
    have extra : Heap.Fresh (withRegion (retain live [(buf, bytes)] ptr bytes.length) dest 48)
        p.readable p.writable 0 0 addr bytes.length :=
      Payload.freshPrior fresh (fun _ hx => hx.imp_left (fun a => .inl a))
    have child : Span (withRegion live ptr bytes.length) (sp + -112) 112 :=
      ctx.env.child.mono fun _ hx => .inl hx
    have stack : Span (withRegion live ptr bytes.length) (r 10) 24 :=
      ctx.copy.copy.stackVec.1.mono fun _ hx => .inl hx
    exact ⟨contents.append earlier (prior.framed child stack keep) top,
      prior.appendWithArray pos space extra⟩
  intro i hi
  exact same _ _ ((ctx.env.caller.field 648 24 (by decide)).field i 8 hi)
    (((belowReader sp).field 648 24 (by decide)).field i 8 hi)
    ((ctx.copy.reserved.away.field 648 24 (by decide)).field i 8 hi)

end BtcLean.Impl.ISA.RV64.Eval.Dup
