import BtcLean.Impl.ISA.RV64.EngineWitnessParseReply

/-!
  # RV64 parser stack effects

  Checked claims:
  * Every receiver flag word survives the pointer spill and scratch writes.
  * Either primitive restores the caller, spills the input pointer and
    preserves the saved link and all bytes outside its stack extent.
  * The transaction, parser arguments, receiver and hash type survive
    every choice of scratch.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {scratch : Memory} {ok : Bool}

/-- The exact primitive response, its register observations and
the memory available to the parser on return. -/
structure ParseAnswer (scratch : Memory) (x y : State) (ok : Bool) : Prop where
  /-- The result comes from the measured request. -/
  reply : parseReply scratch x = some y
  /-- The supplied return address becomes the next instruction. -/
  pc : y.pc = x.regs 1
  /-- The caller's stack pointer is restored. -/
  stack : y.regs 2 = encodingSP
  /-- The caller's goroutine is unchanged. -/
  thread : y.regs 27 = x.regs 27
  /-- The low byte tests the supplied slice. -/
  result : y.regs 10 = parseBit ok
  /-- The first argument occupies its spill slot. -/
  spill : readLE y.mem (encodingSP + 8) 8 = x.regs 10
  /-- The enclosing caller's link survives the spill. -/
  retained : readLE y.mem (encodingSP + 0) 8 = readLE x.mem (encodingSP + 0) 8
  /-- No writes occur beyond the scratch and spill. -/
  frame : Framed x.mem y.mem 0x7000 (parseScratch + 16)

/-- Each modeled reply returns the measured decision while preserving
the enclosing caller's link, for arbitrary lower stack bytes. -/
theorem parseAnswer (top : u.regs 2 = encodingSP)
    (reply : parseReply scratch u = some (resume u (parseBit ok) (parseEffect scratch u))) :
    ∃ v, ParseAnswer scratch u v ok := by
  have frame : Framed (storeLE 8 u.mem (u.regs 2 + 8) (u.regs 10))
      (parseEffect scratch u) 0x7000 parseScratch := by
    intro x n away
    induction n with
    | zero => simp only [readLE]
    | succ n ih =>
      rw [readLE, readLE, ih (fun j hj => away j (by omega))]
      simp only [parseEffect, ite_eq_right (Nat.not_lt.mpr (away n (by omega)))]
  rw [top] at frame
  refine ⟨_, reply, rfl, top, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [resume]
    rw [frame _ _ (separate (by decide) (by decide) (by decide)), Scan.read_eight]
  · simp only [resume]
    rw [frame _ _ (separate (by decide) (by decide) (by decide)),
      (separate (by decide) (by decide) (by decide)).read_store]
  intro x n away
  simp only [resume]
  have spill : DisjointRead (encodingSP + 8) 8 x n :=
    away.storeField (parseScratch + 8) 8 (by decide)
  rw [frame x n (fun j hj => Nat.le_trans (Nat.le_add_right _ 16) (away j hj)),
    spill.read_store]

/-- Neither the pointer spill nor the scratch region changes the live
arguments, transaction, guard, flags or hash type. -/
theorem EncodingState.answerWith {bits : Word}
    (held : EncodingState t u method bits)
    (answer : ParseAnswer scratch u v ok) : EncodingState t v method bits := by
  have frame := answer.frame
  have link := answer.retained
  refine ⟨answer.stack, answer.thread.trans held.thread, ?_, ?_, ?_, held.kept.trans ?_⟩
  · exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans held.guard
  · exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans held.flags
  · unfold Framed at frame
    simp (disch := exact separate (by decide) (by decide) (by decide))
      only [EncodingSaved, link, frame]
    exact held.saved
  exact fun _ _ span gap => frame _ _ (outside (by decide) (by decide) span gap)

/-- The original zero receiver word also survives every service response. -/
theorem EncodingState.answer (held : EncodingState t u method)
    (answer : ParseAnswer scratch u v ok) : EncodingState t v method :=
  held.answerWith answer

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
