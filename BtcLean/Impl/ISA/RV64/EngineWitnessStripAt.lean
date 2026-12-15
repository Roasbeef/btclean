import BtcLean.Impl.ISA.RV64.EngineWitnessStripSlots

/-!
  # A reached tokenizer call inside the RV64 separator filter

  Checked claims:
  * The four spills leave the tokenizer, saved arguments and script live.
  * The linked call supplies the exact tokenizer and a null output pointer.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i pos : Nat} {sig h bytes code : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8} {m heap : Memory}
  {j s t u v a b c : State} {ptr : Word}

/-- The tokenizer and lookup state at a cursor in the measured script. -/
abbrev StripInput (ptr : Word) (code : List UInt8) (pos : Nat) (m : Memory) : Prop :=
  Input m stripTok ptr btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
    btcdRV64Barrier code pos 25

/-- Each call enters the same checked tokenizer with the saved
script, its current offset and a null output pointer. -/
structure StripAt (ptr : Word) (code : List UInt8) (pos : Nat) (s : State) : Prop where
  /-- The call reaches the linked tokenizer. -/
  pc : s.pc = btcdRV64NextBase
  /-- The link leads back to the Boolean test. -/
  link : s.regs 1 = btcdRV64RemoveOpcodeRawBase + 172
  /-- The frame and thread belong to the actual filter. -/
  caller : s.regs 2 = stripSP ∧ s.regs 27 = 0x6000
  /-- The method receives the local tokenizer. -/
  receiver : s.regs 10 = stripTok
  /-- The linked images and the ordered script bytes remain available. -/
  view : StripView ptr code s.mem
  /-- The tokenizer represents the stated position. -/
  input : StripInput ptr code pos s.mem
  /-- The original arguments and link remain in their slots. -/
  slots : StripSlots ptr code s.mem
  /-- No replacement buffer has been allocated. -/
  empty : readLE s.mem (stripSP + 176) 8 = 0

private theorem spillSlots (r : Nat → Word) (slots : StripSlots ptr code m) :
    StripSlots ptr code (stripLocal m stripSP r) := by
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [StripSlots, stripLocal, DisjointRead.read_store]
  exact slots

private theorem spillInput (r : Nat → Word) (input : StripInput ptr code pos m)
    (view : StripView ptr code (stripLocal m stripSP r)) :
    StripInput ptr code pos (stripLocal m stripSP r) := by
  refine ⟨⟨?_, ?_, ?_, view.contents⟩, view.tables, ?_, ?_, view.disabled⟩
  all_goals
    simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [stripLocal, DisjointRead.read_store]
  · exact input.view.basePtr
  · exact input.view.size
  · exact input.view.cursor
  · exact input.capacity
  exact input.clear

/-- Saving the loop variables and entering Next preserves the original
program, all lookup fields and the current tokenizer offset. -/
theorem StripAt.invoke (pc : s.pc = btcdRV64RemoveOpcodeRawBase + 158)
    (top : s.regs 2 = stripSP) (thread : s.regs 27 = 0x6000)
    (tok : s.regs 5 = stripTok) (empty : s.regs 7 = 0)
    (view : StripView ptr code s.mem) (slots : StripSlots ptr code s.mem)
    (input : StripInput ptr code pos s.mem) :
    ∃ t, CheckedTrace permissions s t ∧ StripFrame s.mem t.mem ∧ StripAt ptr code pos t := by
  have image := view.strip
  obtain ⟨t, path, loc, link, sp, g, arg, mem⟩ :=
    stripInvoke (r := s.regs) image.1 image.2.1
      (separate (by decide) (by decide +kernel) (by decide +kernel))
      (writable (by decide) (by decide)) (by decide) top tok
  rw [← pc] at path
  have frame : StripFrame s.mem t.mem := by
    rw [mem]
    apply StripFrame.localFrame
    · unfold stripLocal
      iterate 4 apply Framed.write (by decide)
      exact fun _ _ _ => rfl
    simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [stripLocal, DisjointRead.read_store]
  have env := view.after frame
  refine ⟨t, path, frame, loc, link, ⟨sp, g.trans thread⟩, arg, env, ?_, ?_, ?_⟩
  · rw [mem] at env ⊢
    exact spillInput _ input env
  · rw [mem]
    exact spillSlots _ slots
  rw [mem, stripLocal, DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
    Scan.read_eight, empty]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
