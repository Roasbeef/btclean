import BtcLean.Impl.ISA.RV64.EngineWitnessParseAnswer
import BtcLean.Impl.ISA.Spend.KeyShape

/-!
  # The RV64 key parser response for an empty slice

  The earlier key service requires a positive length. The empty call
  uses its own disjoint guard with the same argument reader, decision,
  pointer spill and scratch memory.

  Checked claims:
  * Only the linked key parser with its exact return link, stack
    pointer and zero length receives this reply.
  * The independent parser rejects the empty slice. The reply preserves
    the caller's link, engine fields and saved arguments.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {t u v : State} {method : UInt8} {scratch : Memory}

/-- The checked zero-length call uses the same byte reader and public
key parser as the nonempty service. -/
def zeroKeyParseReply (scratch : Memory) (t : State) : Option State :=
  if t.pc = btcdRV64ECDSAPubKeyParsesBase ∧
      t.regs 1 = btcdRV64ParseBaseSigAndPubkeyBase + 252 ∧
      t.regs 2 = encodingSP ∧ t.regs 11 = 0 then
    let bytes := ShaReply.argument t.mem (t.regs 10) (t.regs 11)
    some (resume t (parseBit (keyParses bytes)) (parseEffect scratch t))
  else none

/-- The service answers exactly one linked call site with a zero length
and resumes the caller with the computed result and scratch effect. -/
theorem zeroKeyParseReply_iff :
    zeroKeyParseReply scratch t = some u ↔
      t.pc = btcdRV64ECDSAPubKeyParsesBase ∧
      t.regs 1 = btcdRV64ParseBaseSigAndPubkeyBase + 252 ∧ t.regs 2 = encodingSP ∧
      t.regs 11 = 0 ∧ u = resume t (parseBit (keyParses [])) (parseEffect scratch t) := by
  unfold zeroKeyParseReply
  split
  · rename_i h
    rw [h.2.2.2]
    change some (resume t (parseBit (keyParses [])) (parseEffect scratch t)) = some u ↔ _
    simp [h.1, h.2.1, h.2.2.1, eq_comm]
  rename_i h
  exact ⟨by simp, fun ⟨pc, link, top, zero, _⟩ => (h ⟨pc, link, top, zero⟩).elim⟩

/-- The positive key and signature service cannot answer this request. -/
theorem zeroKeyParseReply_disjoint (served : zeroKeyParseReply scratch t = some u)
    (other : Memory) : parseReply other t = none := by
  obtain ⟨pc, _, _, zero, _⟩ := zeroKeyParseReply_iff.mp served
  have different : t.pc ≠ btcdRV64ECDSASignatureParsesBase := by rw [pc]; decide
  simp [parseReply, zero, different]

/-- The public key parser rejects the empty slice by its length. -/
theorem emptyKeyParses : keyParses [] = false :=
  keyParses_of_bad_shape (badShape_of_length (by decide) (by decide))

/-- The exact primitive response, its register observations and
the memory available to the parser on return. -/
structure EmptyKeyParseAnswer (scratch : Memory) (x y : State) : Prop where
  /-- The result comes from the measured request. -/
  reply : zeroKeyParseReply scratch x = some y
  /-- The supplied return address becomes the next instruction. -/
  pc : y.pc = x.regs 1
  /-- The caller's stack pointer is restored. -/
  stack : y.regs 2 = encodingSP
  /-- The caller's goroutine is unchanged. -/
  thread : y.regs 27 = x.regs 27
  /-- The low byte tests the supplied slice. -/
  result : y.regs 10 = parseBit (keyParses [])
  /-- The first argument occupies its spill slot. -/
  spill : readLE y.mem (encodingSP + 8) 8 = x.regs 10
  /-- The enclosing caller's link survives the spill. -/
  retained : readLE y.mem (encodingSP + 0) 8 = readLE x.mem (encodingSP + 0) 8
  /-- No writes occur beyond the scratch and spill. -/
  frame : Framed x.mem y.mem 0x7000 (parseScratch + 16)

/-- Every scratch region produces a checked response with the original
stack pointer, saved link and spilled key pointer. -/
theorem zeroKeyParseAnswer (pc : u.pc = btcdRV64ECDSAPubKeyParsesBase)
    (link : u.regs 1 = btcdRV64ParseBaseSigAndPubkeyBase + 252)
    (top : u.regs 2 = encodingSP) (len : u.regs 11 = 0) (scratch : Memory) :
    ∃ v, EmptyKeyParseAnswer scratch u v := by
  have frame : Framed (storeLE 8 u.mem (u.regs 2 + 8) (u.regs 10))
      (parseEffect scratch u) 0x7000 parseScratch := by
    intro x n away
    induction n with
    | zero => simp only [readLE]
    | succ n ih =>
      rw [readLE, readLE, ih (fun j hj => away j (by omega))]
      simp only [parseEffect, ite_eq_right (Nat.not_lt.mpr (away n (by omega)))]
  rw [top] at frame
  refine ⟨_, (zeroKeyParseReply_iff.mpr ⟨pc, link, top, len, rfl⟩), rfl, top, rfl, rfl, ?_, ?_, ?_⟩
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
theorem EncodingState.emptyAnswer {bits : Word}
    (held : EncodingState t u method bits)
    (answer : EmptyKeyParseAnswer scratch u v) : EncodingState t v method bits := by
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

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
