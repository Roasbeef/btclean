import BtcLean.Impl.ISA.RV64.EvalDupInsert

/-!
  # The RV64 stack items after OP_DUP

  Growth moves the original headers into a larger allocation.
  The appended header points to a separate copy of the top.

  Checked claims:
  * The array doubles in capacity and gains one occupied slot.
  * Every inherited payload retains its bytes.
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

variable {items : StackItems.Items} {program : List UInt8} {next : Word}

/-- The growth return retains all items and the temporary, which
remains separate from every allocation on the main stack. -/
theorem Call.stored
    (ctx : Context p live m r bias fn sp guard canary data stop program)
    (h : Call p live (bias + coreRV64EvalScriptBase) sp guard canary stop slot buf ptr
      bytes r m t items next)
    (pos : 0 < bytes.length)
    (slots : Heap.Fresh (beforeMove (retain live items ptr bytes.length) slot items.length)
      p.readable p.writable 0 0 dest (48 * items.length))
    (fresh : Heap.Fresh (bothArrays (retain live items ptr bytes.length) slot dest items.length)
      p.readable p.writable 0 0 addr bytes.length)
    (grown : StackCopy.Grown (retain live items ptr bytes.length)
      t.regs (sp + -112) slot dest addr items.length t.mem bytes u) :
    Store p live u.mem (r 10) (items ++ [(addr, bytes)]) dest (2 * items.length) ptr bytes.length ∧
      Output.Header u.mem (sp + 648) ptr (ptr + word bytes.length) (ptr + word bytes.length) ∧
      Eval.Copy.Kept live sp (r 10) t.mem u.mem := by
  obtain ⟨_, _, header, top, earlier, keep⟩ := grown
  rw [h.stack] at header keep
  obtain ⟨contents, owned, old⟩ := h.inherited.contents
  obtain ⟨prior, _, temp⟩ := owned.withReader old h.fresh
  have same : Eval.Copy.Kept live sp (r 10) t.mem u.mem :=
    fun _ _ span => keep _ _ (retainedSpan span)
  have occupied := h.inherited.pos
  refine ⟨installed (by simp) (by simp; omega)
    (by simpa only [List.length_append, List.length_cons, List.length_nil] using header)
    ?_ temp, h.item.1.after ?_, same⟩
  · have space : Heap.Fresh (retain live items ptr bytes.length)
        p.readable p.writable 0 0 dest (48 * items.length) :=
      Payload.freshPrior slots (fun _ hx => .inl hx)
    have extra : Heap.Fresh
        (withRegion (retain live items ptr bytes.length) dest (48 * items.length))
        p.readable p.writable 0 0 addr bytes.length :=
      Payload.freshPrior fresh (fun _ hx => hx.imp_left (fun a => .inl a))
    have child : Span (withRegion live ptr bytes.length) (sp + -112) 112 :=
      ctx.env.child.mono fun _ hx => .inl hx
    have stack : Span (withRegion live ptr bytes.length) (r 10) 24 :=
      ctx.copy.copy.stackVec.1.mono fun _ hx => .inl hx
    unfold Payload.Appended
    rw [show 24 * (2 * items.length) = 48 * items.length by omega]
    exact ⟨contents.append earlier (prior.framed child stack keep) top,
      prior.appendWithArray pos space extra⟩
  intro i hi
  exact same _ _ ((ctx.env.caller.field 648 24 (by decide)).field i 8 hi)
    (((belowReader sp).field 648 24 (by decide)).field i 8 hi)
    ((ctx.copy.reserved.away.field 648 24 (by decide)).field i 8 hi)

end BtcLean.Impl.ISA.RV64.Eval.Dup
