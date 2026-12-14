import BtcLean.Impl.ISA.RV64.EvalDupFrame

/-!
  # RV64 OP_DUP from interpreter entry to stack growth

  At the growth call the original stack and temporary coexist.
  The original payloads stay live while the helper relocates
  the headers.

  Checked claims:
  * The actual call preserves the loop cursor and exit frame.
  * The helper receives the inherited stack and independent copy
    with the arguments and link fixed by the linked instructions.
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

/-- The checked interpreter prefix and its exact allocation and
copy path end at the call into the growth helper. -/
def Invoke (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp slot buf ptr : Word) (bytes : List UInt8) (s t : State) : Prop :=
  ∃ h, CheckedTrace p s h ∧ h.pc = base + 4600 ∧
    ToGrowth p (protect live [(buf, bytes)] slot 1) response base fn sp buf ptr bytes.length h t

/-- The helper sees both the array it must grow and the exact
temporary source. The cursor and exit frame remain ready to use. -/
structure Call (p : Permissions) (live : Word → Prop) (base sp guard canary stop : Word)
    (slot buf ptr : Word) (bytes : List UInt8) (r : Nat → Word) (m : Memory)
    (t : State) (items : StackItems.Items := [(buf, bytes)]) (next : Word := stop) : Prop where
  /-- The linked target is the full-stack helper. -/
  pc : t.pc = base + -0x4b752
  /-- The continuation reloads the temporary for deletion. -/
  link : t.regs 1 = base + 4752
  /-- The caller's stack object is the destination. -/
  stack : t.regs 10 = r 10
  /-- The insertion point is the end of the occupied array. -/
  endPtr : t.regs 11 = slot + word (24 * items.length)
  /-- The source is the local temporary. -/
  source : t.regs 12 = sp + 648
  /-- The call preserves the interpreter's live registers. -/
  regs : Live r sp t.regs
  /-- The end register still holds the script limit. -/
  last : t.regs 27 = stop
  /-- The cursor remains at the byte immediately after OP_DUP. -/
  cursor : readLE t.mem (sp + 208) 8 = next
  /-- The condition stack is empty. -/
  balanced : readLE t.mem (sp + 96) 8 = 0
  /-- The original saved registers and caller are available. -/
  exit : ∃ saved, ExitFrame p saved t.mem base sp guard canary r
  /-- The first script's items fill the original allocation. -/
  inherited : Inherited p live t.mem r items slot items.length
  /-- The temporary comes from the last occupied item. -/
  lastItem : items.getLast? = some (buf, bytes)
  /-- The inherited stack fits the original stack limit. -/
  limit : items.length ≤ 1000
  /-- The temporary is fresh even with the old array and data live. -/
  fresh : Heap.Fresh (protect live items slot items.length)
    p.readable p.writable 0 0 ptr bytes.length
  /-- The temporary holds the original bytes. -/
  item : Output.Holds t.mem (sp + 648) ptr (ptr + word bytes.length) bytes
  /-- Reads outside the frames and outputs retain their entry values. -/
  prior : Payload.CopiedReads live r sp m t.mem
  /-- All live code is still loaded. -/
  images : Payload.Sequence.Images p live m t.mem

/-- The checked prefix through the library calls keeps live code mapped. -/
theorem Invoke.mapped (path : Invoke p live response base fn sp slot buf ptr bytes s t) :
    Payload.Sequence.Images p live s.mem t.mem := by
  obtain ⟨_, prefixRun, _, call⟩ := path
  intro _ _ image exec span
  exact call.mapped (prefixRun.mapped image exec.2) exec (protectSpan span)

open Payload (AppendLibrary)

/-- Dispatch, allocation and copying use the interpreter's own
state. The caller supplies runtime contracts only at reached calls. -/
theorem invoke
    (ctx : Context p live m r bias fn sp guard canary data stop [0x76])
    (prior : Inherited p live m r [(buf, bytes)] slot 1)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (table : Text.Mapped (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch m)
    (apart : Numeric.SeparateData r sp (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (reader : DisjointRead (sp + -112) 112 (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (read : DataAccess p.readable (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + 156) 4)
    (lib : AppendLibrary p live bias fn sp r m bytes.length)
    (runtime : ∀ h, CheckedTrace p ⟨bias + coreRV64EvalScriptBase, r, m⟩ h →
      h.pc = bias + coreRV64EvalScriptBase + 4600 →
      Allocate p (protect live [(buf, bytes)] slot 1) response (bias + coreRV64EvalScriptBase)
        sp bytes.length h)
    (move : 1 < bytes.length →
      Memmove.Runtime p (protect live [(buf, bytes)] slot 1) fn response) :
    let base := bias + coreRV64EvalScriptBase
    ∃ ptr t, Invoke p live response base fn sp slot buf ptr bytes ⟨base, r, m⟩ t ∧
      Call p live base sp guard canary stop slot buf ptr bytes r m t := by
  obtain ⟨h, path, pc, regs, last, cursor, balanced, frame, saved, exit⟩ :=
    enter ctx.prog table apart reader read
  have env := temporaryAt ctx prior path regs frame
  have top := regs.1
  have alloc := runtime h path pc
  have eta : (⟨bias + coreRV64EvalScriptBase + 4600, h.regs, h.mem⟩ : State) = h := by rw [← pc]
  have library : Library p (protect live [(buf, bytes)] slot 1) response bias fn
      (h.regs 2) bytes.length h.mem := by
    intro many
    obtain ⟨⟨image, ex, access, value, aligned⟩, code, cell, low, safe, _⟩ := lib many
    have same := (frame _ _ low safe.1).trans (pending_read _ safe.2)
    exact ⟨⟨path.mapped image ex.2, ex, access, same.trans value, aligned⟩,
      protectSpan code, protectSpan cell, top.symm ▸ safe.1, move many⟩
  obtain ⟨ptr, t, run, fresh, here, link, dst, endPtr, src, held, kept, full⟩ :=
    env.reachGrowth pos bound (by rw [top, eta]; exact alloc) library
  rw [top] at src kept full
  rw [top, eta] at run
  have before := prior.afterRead ctx.copy frame (out := h.mem) (fun _ _ _ => rfl)
  have start : Invoke p live response (bias + coreRV64EvalScriptBase) fn sp slot buf ptr
      bytes ⟨bias + coreRV64EvalScriptBase, r, m⟩ t := ⟨h, path, pc, run⟩
  have keep : Heap.Preserved live (sp + 648) 24 h.mem t.mem :=
    fun _ _ span => kept _ _ (protectSpan span)
  have field := slotRead keep ctx.env.caller
  obtain ⟨_, gp, tp, stack, scr, err⟩ := regs
  refine ⟨ptr, t, start, here, link, dst.trans stack, endPtr, src,
    ⟨(held _ (by decide)).trans top, (held _ (by decide)).trans gp,
      (held _ (by decide)).trans tp, (held _ (by decide)).trans stack,
      (held _ (by decide)).trans scr, (held _ (by decide)).trans err⟩,
    (held _ (by decide)).trans last, (field _ (by decide) (by decide)).trans cursor,
    (field _ (by decide) (by decide)).trans balanced, ⟨saved,
      exitAfter ctx.copy exit (run.mapped exit.image exit.exec env.code) keep⟩,
    inheritedAfter ctx.copy before kept, rfl, by simp, fresh, full, ?_, start.mapped⟩
  intro a n span low high _
  exact (keep a n span (high.storeField 648 24 (by decide))).trans (frame a n low high)

end BtcLean.Impl.ISA.RV64.Eval.Dup
