import BtcLean.Impl.ISA.X86.EngineWitnessParseHeld
import BtcLean.Impl.ISA.Spend.KeyShape

/-!
  # The x86-64 public-key parser on a zero-byte argument

  The empty-key case uses the measured key parser site, the parser's
  pushed return link and the original spill and scratch policy. The
  existing service for nonempty keys and signature prefixes is unchanged.

  Checked claims:
  * Exactly the linked zero-length key request receives this reply.
  * The reply uses the original parser on the represented empty slice.
  * It preserves the return word, caller registers and active parser slots.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (separate)
open X86.NewEngine X86.Execute
open Scan (Framed)

set_option maxRecDepth 65536

variable {scratch : Memory} {out t u : State} {method : UInt8}

/-- The measured empty key receives the parser's ordinary result and
callee memory effects for the actual inbound slice. -/
def zeroKeyParseReply (scratch : Memory) (t : State) : Option State :=
  if t.pc = btcdAMD64ECDSAPubKeyParsesBase ∧
      readLE t.mem (t.regs 4) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 331 ∧ t.regs 3 = 0 then
    let bytes := ShaReply.argument t.mem (t.regs 0) (t.regs 3)
    some (resume t (parseBit (keyParses bytes)) (parseEffect scratch t))
  else none

/-- The linked PC, pushed return address and zero length characterize
the empty response and fix its exact resumed state. -/
theorem zeroKeyParseReply_iff :
    zeroKeyParseReply scratch t = some u ↔
      t.pc = btcdAMD64ECDSAPubKeyParsesBase ∧
      readLE t.mem (t.regs 4) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 331 ∧
      t.regs 3 = 0 ∧ u = resume t (parseBit (keyParses [])) (parseEffect scratch t) := by
  unfold zeroKeyParseReply
  split
  · rename_i h
    rw [h.2.2]
    change some (resume t (parseBit (keyParses [])) (parseEffect scratch t)) = some u ↔ _
    simp [h.1, h.2.1, eq_comm]
  rename_i h
  exact ⟨by simp, fun ⟨pc, link, zero, _⟩ => (h ⟨pc, link, zero⟩).elim⟩

/-- The existing two-site reply cannot serve this empty-key request. -/
theorem zeroKeyParseReply_disjoint (served : zeroKeyParseReply scratch t = some u)
    (other : Memory) : parseReply other t = none := by
  obtain ⟨pc, _, zero, _⟩ := zeroKeyParseReply_iff.mp served
  have different : t.pc ≠ btcdAMD64ECDSASignatureParsesBase := by rw [pc]; decide
  simp [parseReply, zero, different]

/-- The public-key parser rejects the empty slice by its length. -/
theorem emptyKeyParses : keyParses [] = false :=
  keyParses_of_bad_shape (badShape_of_length (by decide) (by decide))

/-- The linked empty-key response supplies the actual parser argument,
the checked result byte, all nonvolatile registers and the caller frame. -/
structure EmptyKeyParseAnswer (scratch : Memory) (t u : State) : Prop where
  /-- This call receives the exact empty-input response. -/
  response : zeroKeyParseReply scratch t = some u
  /-- Reading the inbound slice needs no key bytes. -/
  input : ShaReply.argument t.mem (t.regs 0) (t.regs 3) = []
  /-- Execution resumes from the actual link. -/
  pc : u.pc = readLE t.mem (t.regs 4) 8
  /-- The normal return consumes one stack word. -/
  stack : u.regs 4 = valueFrame + 56
  /-- The nonvolatile registers retain their values. -/
  abi : u.regs 5 = t.regs 5 ∧ u.regs 14 = t.regs 14 ∧ u.fsBase = t.fsBase ∧
    u.regs 46 = t.regs 46 ∧ u.regs 47 = t.regs 47
  /-- The caller inspects AL. -/
  result : (u.regs 0).truncate 8 = 0
  /-- The single spilled argument is the original data pointer. -/
  spill : readLE u.mem (t.regs 4 + 8) 8 = t.regs 0
  /-- The pushed return word itself remains intact. -/
  retained : readLE u.mem (t.regs 4) 8 = readLE t.mem (t.regs 4) 8
  /-- Only private scratch and the spill can differ from incoming memory. -/
  frame : Framed t.mem u.mem 0x7000 (parseScratch + 16)

private theorem emptyResumed (s : State) (r : Word) (m : Memory) :
    (resume s r m).mem = m := rfl

/-- For every scratch choice the linked zero-byte request returns the
ordinary parser result and satisfies all caller-visible ABI requirements. -/
theorem zeroKeyParseAnswer
    (request : ParseRequest t btcdAMD64ECDSAPubKeyParsesBase btcdAMD64ECDSAPubKeyParses
      (btcdAMD64ParseBaseSigAndPubkeyBase + 331) []) (scratch : Memory) :
    ∃ u, EmptyKeyParseAnswer scratch t u := by
  obtain ⟨pc, _, top, link, _, _, _, len, _, bytes⟩ := request
  let answer := resume t (parseBit (keyParses [])) (parseEffect scratch t)
  have mem : answer.mem = parseEffect scratch t := emptyResumed _ _ _
  refine ⟨answer, zeroKeyParseReply_iff.mpr ⟨pc, link, len, rfl⟩,
    ShaReply.reads (bytes := []) len (by decide) bytes, rfl, ?_,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · change t.regs 4 + 8 = valueFrame + 56
    rw [top]
    rfl
  · change (parseBit (keyParses [])).truncate 8 = 0
    rw [emptyKeyParses]
    rfl
  · rw [mem, parsePointer top]
  · rw [mem, top]
    exact parseKeep top (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
  rw [mem]
  exact parseFrame top

/-- The empty-key response preserves all active parser slots and
outside memory for this invocation. -/
theorem ParseHeld.emptyAnswer (held : ParseHeld out t method)
    (reply : EmptyKeyParseAnswer scratch t u) : ParseHeld out u method := by
  obtain ⟨bp, g, tls, lo, hi⟩ := reply.abi
  refine ⟨⟨bp.trans held.regs.1, g.trans held.regs.2⟩, ⟨tls.trans held.abi.1,
    lo.trans held.abi.2.1, hi.trans held.abi.2.2⟩, ?_, ?_⟩
  · have frame := reply.frame
    unfold Framed at frame
    simp (disch := exact separate (by decide) (by decide) (by decide))
      only [EncodingSaved, frame]
    exact held.saved
  intro a n gap
  have lo : parseScratch + 16 ≤ parseExtent := by decide
  exact (reply.frame _ _ (fun i hi => lo.trans (gap i hi))).trans (held.frame _ _ gap)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
