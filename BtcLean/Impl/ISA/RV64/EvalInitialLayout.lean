import BtcLean.Impl.ISA.RV64.EvalInitialLoop

/-!
  # Resources for growing a full stack of Core vectors

  Checked claims:
  * The helper can relocate every header, including a null vector.
  * A bulk transfer uses the import from the original loaded image.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items)
open Sequence
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf array : Word} {r : Nat → Word}
  {m : Memory} {s : State} {cap count j : Nat} {token : Script.Token}
  {program bytes : List UInt8} {items : Items}

/-- All occupied slots move when the interpreter expands a full array. -/
theorem Loop.growth
    (setup : Context p live m r bias fn sp guard canary data stop program)
    (h : Loop p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array items.length buf cap cursor s j) (small : items.length ≤ 1000) :
    let base := bias + coreRV64EvalScriptBase
    StackCopy.GrowthInputs p (retain live items buf cap) s.mem
      (Full.arguments base s.regs array items.length)
      (base + -0x4b752) (s.regs 2 + -112) guard canary array items.length := by
  have top := h.regs.1.1
  have dst := h.regs.1.2.2.2.1
  have slots := h.stack.contents.2.1.withReader h.stack.contents.2.2 h.stack.reader
  dsimp only
  rw [top]
  refine setup.growthAt h.frame.prior h.images h.frame.check top setup.copy.copy.link
    dst rfl ?_ h.stack.header slots.2.1 h.stack.pos small
  simp only [Full.arguments, top]
  exact setup.copy.copy.source

/-- The live frame, old slots and decoded bytes supply a full-stack
insertion at any opcode position. -/
theorem Loop.full
    (setup : Context p live m r bias fn sp guard canary data stop program)
    (h : Loop p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array items.length buf cap cursor s j) (small : items.length ≤ 1000)
    (vec : Output.Holds s.mem (sp + 312) buf (buf + word cap) bytes)
    (fits : bytes.length ≤ cap) :
    Full.Layout p (retain live items buf cap) s.mem (bias + coreRV64EvalScriptBase)
      guard canary s.regs array buf items.length cap bytes := by
  have code := setup.prog.ready
  have b := setup.copy
  have space := h.stack.contents.2.1.withReader h.stack.contents.2.2 h.stack.reader
  have span := StackItems.regionSpan live space.2.2.2.1.1
  have top := h.regs.1.1
  have dst := h.regs.1.2.2.2.1
  refine ⟨h.images code.text code.exec b.reserved.image, code.exec, retainedSpan b.reserved.image,
    h.growth setup small, retainedSpan b.factor, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    StackItems.prior _ span, ?_, ?_, ?_, fits, ?_⟩
  all_goals try simp only [top, dst]
  · exact b.reserved.factor
  · exact retainedSpan setup.env.caller
  · exact setup.prog.access
  · exact h.frame.refs
  · exact b.reserved.away
  · exact h.frame.minimal
  · exact h.frame.alt
  · exact h.frame.last
  · exact (space.2.2.apart setup.env.child).flip
  · exact (space.2.2.apart b.copy.stackVec.1).flip
  · simpa using space.2.2.1.2.1.field 0 bytes.length (by simpa using fits)
  · exact vec

/-- The live import slot still names the original library before a
multibyte insertion, including when the stack was inherited. -/
theorem Loop.resolved
    (setup : Context p live m r bias fn sp guard canary data stop program)
    (h : Loop p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array count buf cap cursor s j)
    (member : token ∈ Script.Token.readAll program) (many : 1 < token.data.length) :
    Memmove.Resolved p bias fn s.mem ∧
    Span live (bias + coreRV64MemmovePLTBase) coreRV64MemmovePLT.size ∧
    Span live (bias + coreRV64MemmoveSlot) 8 ∧
    DisjointRead (sp + -112) 112 (bias + coreRV64MemmoveSlot) 8 := by
  obtain ⟨⟨image, exec, access, value, aligned⟩, code, slot, low, safe, away⟩ :=
    setup.loader token member many
  have same := (h.frame.prior _ _ slot low safe.1 away).trans (pending_read _ safe.2)
  exact ⟨⟨h.images image exec code, exec, access, same.trans value, aligned⟩, code, slot, low⟩

/-- A full array needs the same allocation and copy responses at
every opcode position. -/
theorem Loop.fullHeap
    (setup : Context p live m r bias fn sp guard canary data stop program)
    (h : Loop p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array items.length buf cap cursor s j)
    (pc : s.pc = bias + coreRV64EvalScriptBase + 400)
    (member : token ∈ Script.Token.readAll program)
    (runtime : InsertHeap p (retain live items buf cap) response (bias + coreRV64EvalScriptBase)
      fn array buf items.length items.length token.data.length s) :
    Full.Runtime p (retain live items buf cap) response bias fn array buf items.length
      token.data.length s.regs s.mem := by
  obtain ⟨site, rs, mem⟩ := s
  dsimp only at pc
  subst site
  rw [InsertHeap, ite_eq_left rfl] at runtime
  refine ⟨?_, runtime.2⟩
  intro many
  obtain ⟨target, code, slot, low⟩ := h.resolved setup member many
  have top := h.regs.1.1
  dsimp only at top ⊢
  rw [top]
  exact ⟨target, retainedSpan code, writableApart setup.copy.copy.write target.2.1.2,
    retainedSpan slot, low, runtime.1 many⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Initial
