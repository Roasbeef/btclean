import BtcLean.Impl.ISA.RV64.EvalEmptyFull
import BtcLean.Impl.ISA.RV64.EvalInitialPool

/-!
  # Advancing the RV64 loop after an empty final item

  The empty push increases the number of live headers without
  adding a payload buffer. The temporary reader keeps its existing
  allocation until interpreter cleanup.

  Checked claims:
  * A null slot preserves the exact preceding payloads and ownership.
  * The checked insertion advances once and reaches balanced exhaustion.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Backed buffers withItems_buffers)
open Sequence
open SequencePool (Earlier headers reader)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop}
  {sp guard canary data stop old buf array : Word} {r : Nat → Word}
  {m heap out : Memory} {s t : State} {cap j : Nat} {op : UInt8}
  {program : List UInt8} {items : Items}

/-- The occupied array grows by one null slot, leaving the same
independent payload allocations in their original order. -/
theorem growNullEntries
    (result : Full.Result (withItems live items) r old array buf 0 items.length cap [] m out)
    (contents : Contents m old items) (owned : Backed live p.readable p.writable items)
    (frame : Span live (r 2 + -112) 112) (stack : Span live (r 9) 24)
    (slots : Heap.Fresh (StackCopy.beforeMove (withItems live items) old items.length)
      p.readable p.writable 0 0 array (48 * items.length)) :
    Entries p live out array (2 * items.length) (items ++ [(0, [])]) := by
  have space : Heap.Fresh (withItems live items) p.readable p.writable 0 0
      array (48 * items.length) := freshPrior slots (fun _ h => .inl h)
  have retained := owned.framed frame stack result.kept
  have eq : buffers (items ++ [(0, [])]) = buffers items := by simp [buffers]
  refine ⟨contents.append result.earlier retained result.top, ⟨?_, eq.symm ▸ owned.owned⟩, ?_⟩
  · intro a mem
    rcases List.mem_append.mp mem with oldItem | added
    · exact owned.null a oldItem
    simpa using added
  rw [← Nat.mul_assoc, ← withItems_buffers, eq, withItems_buffers]
  exact space

/-- The current stack of allocated data is also a stack in which
empty slots are permitted. -/
theorem asLoop {base cursor : Word} {count : Nat}
    (h : Current p live base sp guard canary stop r m items array count buf cap cursor s) :
    Loop p live base sp guard canary stop r m items array count buf cap cursor s items.length := by
  obtain ⟨pos, fits, header, ⟨contents, owned, slots⟩, allocated⟩ := h.stack
  exact ⟨h.regs, h.frame, ⟨pos, fits, header, ⟨contents, owned.backed, slots⟩, allocated⟩,
    h.vector, h.cur, h.images⟩

/-- Dispatching a final empty push grows a full stack, preserves the
allocated reader and reaches the success branch at the script end. -/
theorem Loop.growNull
    (setup : Context permissions live m r 0 0x5300 sp guard canary data stop program)
    (h : Loop permissions live coreRV64EvalScriptBase sp guard canary stop r m items
      (headers items.length) items.length (reader cap) cap stop s j)
    (pc : s.pc = coreRV64EvalScriptBase + 400) (ok : s.regs 10 = 1)
    (opcode : readLE s.mem (sp + 204) 4 = word op.toNat) (low : op.toNat ≤ 78)
    (vec : Output.Holds s.mem (sp + 312) (reader cap) (reader cap + word cap) [])
    (small : items.length < 1000) (index : j ≤ items.length)
    (early : Earlier live items) (bound : cap ≤ 520)
    (src : Source permissions live sp stop r m stop []) :
    let base := coreRV64EvalScriptBase
    let held := retain live items (reader cap) cap
    let array := headers (2 * items.length)
    ∃ t, Full.ViaNull held (headers items.length) array items.length s t ∧
      t.pc = base + 11122 ∧ Loop permissions live base sp guard canary stop r m
        (items ++ [(0, [])]) array (2 * items.length) (reader cap) cap stop t (j + 1) := by
  obtain ⟨site, rs, heap⟩ := s
  dsimp only at pc
  subst site
  have top : rs 2 = sp := h.regs.1.1
  have stack : rs 9 = r 10 := h.regs.1.2.2.2.1
  have ready := h.stack.contents.2.1.withReader h.stack.contents.2.2 h.stack.reader
  have root : Span (withRegion live (reader cap) cap) (rs 9) 24 := by
    rw [stack]
    exact setup.copy.copy.stackVec.1.mono (fun _ hx => .inl hx)
  have layout := h.full setup small.le vec (Nat.zero_le _)
  obtain ⟨u, path, slots, loc, held, flag, result⟩ :=
    Full.nullPush layout ok h.regs.2.1 h.regs.2.2.2.1
      (by simpa only [top] using opcode) low early small bound
  have child : Span (withRegion live (reader cap) cap) (rs 2 + -112) 112 := by
    rw [top]
    exact setup.env.child.mono (fun _ hx => .inl hx)
  have added := growNullEntries result h.stack.contents.1 ready.1 child root slots
  have prior := h.stack.pos
  have store := installedSlots (by simp) (by simp; omega)
    (by simpa only [List.length_append, List.length_cons, List.length_nil, stack]
          using result.stack) added ready.2.2
  have keep : Eval.Copy.Kept live sp (r 10) heap u.mem := by
    rw [← top, ← stack]
    exact fun _ _ span => result.kept _ _ (retainedSpan span)
  obtain ⟨t, tailRun, site, next⟩ :=
    advanceSlots setup loc (h.regs.held held flag) (index.trans_lt small)
      (h.frame.insertAt setup.copy keep) store
      (by simpa only [top] using result.reader.1)
      ((Eval.Copy.slot keep setup.copy.reserved 208 (by decide)).trans h.cur) src
      (fun image ex span => path.mapped (h.images image ex span) ex (retainedSpan span))
  obtain ⟨regs, back, run, call, growth, rest⟩ := path
  rw [nextPC, ite_eq_left rfl] at site
  exact ⟨t, ⟨regs, back, run, call, growth, rest.trans tailRun⟩, site, next⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Initial
