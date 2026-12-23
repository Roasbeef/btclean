import BtcLean.Impl.ISA.RV64.EvalBothZeroRead

/-!
  # Growing the RV64 stack from one null slot to two

  Neither token owns a payload allocation. The linked full-stack
  helper still relocates the first header and appends a second one.

  Checked claims:
  * No reader allocation is needed for the growth helper.
  * The limit test observes two occupied slots and a null reader.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion)
open Sequence
open SequencePool (Low headers reader)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop}
  {base bias fn sp guard canary data stop cursor array : Word}
  {r : Nat → Word} {m : Memory} {s : State} {op : UInt8} {program : List UInt8}

/-- A null reader adds no protected buffer to the existing payloads. -/
theorem retainNull (live : Word → Prop) (items : Items) :
    retain live items (SequencePool.reader 0) 0 = withItems live items := by
  have empty : withRegion live (SequencePool.reader 0) 0 = live := by
    funext x
    simp [withRegion]
  rw [retain, empty]

/-- A null temporary and the sole occupied header supply the full
insertion layout, including the exact zero-length reader. -/
theorem BothZeroRead.layout
    (setup : Context p live m r bias fn sp guard canary data stop program)
    (h : BothZeroRead p live (bias + coreRV64EvalScriptBase) sp guard canary stop
      r m array cursor op s) :
    let base := bias + coreRV64EvalScriptBase
    Full.Layout p (retain live [(0, [])] (SequencePool.reader 0) 0)
      s.mem base guard canary s.regs array (SequencePool.reader 0) 1 0 [] := by
  have top := h.regs.1.1
  have dst := h.regs.1.2.2.2.1
  have b := setup.copy
  have code := setup.prog.ready
  have slots : Heap.Fresh (retain live [(0, [])] (SequencePool.reader 0) 0)
      p.readable p.writable 0 0 array 24 := by
    rw [retainNull, withZero]
    exact h.alloc
  refine ⟨h.images code.text code.exec b.reserved.image, code.exec, retainedSpan b.reserved.image,
    ?_, retainedSpan b.factor, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ⟨by decide, by simp⟩, ?_, ?_, ⟨by decide, by simp⟩,
    le_rfl, ?_⟩
  all_goals try simp only [top, dst]
  · refine setup.growthAt (items := [(0, [])]) h.frame.prior h.images h.frame.check
      top b.copy.link dst rfl ?_ h.header slots (by decide) (by decide)
    simp only [Full.arguments, top]
    exact b.copy.source
  · exact b.reserved.factor
  · exact retainedSpan setup.env.caller
  · exact setup.prog.access
  · exact h.frame.refs
  · exact b.reserved.away
  · exact h.frame.minimal
  · exact h.frame.alt
  · exact h.frame.last
  · intro i hi
    omega
  · intro i hi
    omega
  · exact ⟨h.reader, by simp⟩

/-- The checked insertion leaves two occupied null headers, with
the reader still null and the final cursor intact. -/
theorem BothZeroRead.grow
    (setup : Context permissions live m r 0 0x5300 sp guard canary data stop program)
    (h : BothZeroRead permissions live coreRV64EvalScriptBase sp guard canary stop
      r m (headers 1) stop op s) (low : Low live) (push : op.toNat ≤ 78) :
    let base := coreRV64EvalScriptBase
    ∃ t, Full.ViaNull live (headers 1) (headers 2) 1 s t ∧
      t.pc = base + 508 ∧ Registers r sp stop 1 t.regs ∧
      Stable permissions live base sp guard canary r m t.mem ∧
      Output.Header t.mem (r 10) (headers 2) (headers 2 + 48) (headers 2 + 48) ∧
      Entries permissions live t.mem (headers 2) 2 [(0, []), (0, [])] ∧
      readLE t.mem (sp + 312) 8 = 0 ∧ readLE t.mem (sp + 208) 8 = stop ∧
      Images permissions live m t.mem := by
  obtain ⟨site, rs, heap⟩ := s
  have pc := h.pc
  dsimp only at pc
  subst site
  have top : rs 2 = sp := h.regs.1.1
  have stack : rs 9 = r 10 := h.regs.1.2.2.2.1
  have layout := BothZeroRead.layout setup h
  obtain ⟨u, path, slots, loc, held, flag, result⟩ :=
    Full.nullPush (items := [(0, [])]) (cap := 0) (op := op) (r := rs)
      layout h.ok h.regs.2.1 h.regs.2.2.2.1
      (by rw [top]; exact h.opcode) push (earlierZero low) (by decide) (by decide)
  rw [retainNull] at result slots path
  have item : StackItems.Contents heap (headers 1) [(0, [])] := by
    intro i ok
    obtain rfl : i = 0 := by simpa using ok
    simpa [word] using (show Output.Holds heap (headers 1) 0 0 [] from ⟨h.empty, by simp⟩)
  have child : Span live (rs 2 + -112) 112 := by rw [top]; exact setup.env.child
  have root : Span live (rs 9) 24 := by rw [stack]; exact setup.copy.copy.stackVec.1
  have entries := growNullEntries result item .zero child root slots
  rw [withZero] at result path
  have keep : Eval.Copy.Kept live sp (r 10) heap u.mem := by
    rw [← top, ← stack]
    exact result.kept
  exact ⟨u, path, loc, h.regs.held held flag, h.frame.insertAt setup.copy keep,
    by rw [← stack]; exact result.stack, entries,
    by rw [← top]; exact result.reader.1.1,
    (Eval.Copy.slot keep setup.copy.reserved 208 (by decide)).trans h.cur,
    fun image ex span => path.mapped (h.images image ex span) ex span⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Initial
