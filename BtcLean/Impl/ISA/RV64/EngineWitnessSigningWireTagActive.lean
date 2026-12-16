import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagFast

/-!
  # The live RV64 binary fast encoder frame

  Checked claims:
  * The link gap and fast encoder return survive all ten argument stores.
  * The dispatcher keeps the original slice and type pair.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The fast encoder can return to its caller and the outer
binary writer still has the original transaction writer and method. -/
structure FastLive (baseMem : Memory) (method : UInt8) (prior : List UInt8)
    (m : Memory) : Prop where
  /-- The original writer and its slots are intact. -/
  held : TagHeld baseMem method prior m
  /-- The new link points back to the real writer continuation. -/
  link : readLE m (fastSP + 0) 8 = btcdRV64BinaryWriteBase + 116

/-- The original transaction writer and both saved links survive
the guarded frame and second series of checked stores. -/
theorem TagHeld.activate (held : TagHeld baseMem method prior s.mem)
    (start : s.pc = btcdRV64BinaryFastBase)
    (link : s.regs 1 = btcdRV64BinaryWriteBase + 116)
    (top : s.regs 2 = tagSP) (gor : s.regs 27 = 0x6000) (args : FastArgs s.regs) :
    ∃ t, CheckedTrace permissions s t ∧ FastLive baseMem method prior t.mem ∧
      t.pc = btcdRV64BinaryFastBase + 82 ∧ t.regs 2 = fastSP ∧ t.regs 27 = 0x6000 ∧
      FastArgs t.regs := by
  have code := held.ready.pool.binaryFast
  obtain ⟨a, first, pc, sp, thread, p, n, c, tab, obj, typ, value, mem⟩ :=
    wireTagPrologue (sp := fastSP) code.1 code.2.1
      (separate (by decide) (by decide +kernel) (by decide))
      (writable (by decide) (by decide)) (by decide) top
      (by rw [gor]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [gor, top, held.ready.guard]; decide)
  rw [← start] at first
  have frame : Framed s.mem a.mem fastSP 248 := mem.symm ▸ fastSaved_frame
  have gap : readLE a.mem (tagSP + 0) 8 = readLE s.mem (tagSP + 0) 8 := by
    change readLE a.mem (fastSP + 184) 8 = _
    rw [mem, fastSaved]
    simp (disch := decide) only [DisjointRead.read_field]
    rfl
  have saved := held.stack frame (by decide) (by decide) gap
  have image := saved.ready.pool.binaryFast
  obtain ⟨ptr, len, cap, table, order, desc, src⟩ := args
  obtain ⟨t, next, addr, regs, out⟩ :=
    wireTagInspect image.1 image.2.1 (separate (by decide) (by decide +kernel) (by decide))
      (writable (by decide) (by decide)) (by decide) sp (typ.trans desc)
  rw [← pc] at next
  have stack : Framed a.mem t.mem (fastSP + 192) 40 := out.symm ▸ fastSpills_frame
  refine ⟨t, first.trans next, ⟨saved.stack stack (by decide) (by decide) ?_, ?_⟩,
    addr, ?_⟩
  · exact stack _ _ (separate (by decide) (by decide) (by decide))
  · rw [stack _ _ (separate (by decide) (by decide) (by decide)), mem, fastSaved]
    simp (disch := decide) only [DisjointRead.read_field, readLE_store64, link]
  rw [regs]
  exact ⟨sp, thread.trans gor, p.trans ptr, n.trans len, c.trans cap, tab.trans table,
    obj.trans order, typ.trans desc, value.trans src⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
