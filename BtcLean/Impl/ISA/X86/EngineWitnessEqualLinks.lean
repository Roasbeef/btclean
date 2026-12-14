import BtcLean.Impl.ISA.X86.EngineWitnessEqualStack

/-!
  # Recovering the x86-64 wrapper after opcodeEqual

  Checked claims:
  * The comparison bit selects either the matched allocation or
    the nil slice at the same continuation.
  * The caller observes the complete stack, saved opcode, engine,
    frame pointer and dispatcher return link.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)


open BtcLean.Impl.ISA.RV64.EngineWitness (priorSpan)

variable {s t post : State} {bit : Bool} {pk : List UInt8}

/-- The wrapper retains the opcode and engine arguments for
abstractVerify as well as the original dispatcher frame. -/
def VerifyLinks (heap : Memory) : Prop :=
  readLE heap (equalFrame + 472) 8 = record btcdAMD64OpcodesBase 136 ∧
  readLE heap (equalFrame + 504) 8 = window 0 ∧
  readLE heap (equalFrame + 456) 8 = child old + 32 ∧
  readLE heap (equalFrame + 464) 8 = btcdAMD64DispatchOpcodeBase + 1541

/-- The exact memory at the two nested pops and the optional
allocation preserves every field the outer wrapper will reload. -/
theorem PlacedEqual.links (place : PlacedEqual bit t post) (enc : Encoded bit s t)
    (seen : Compared v s) {z : State} (call : EqualCall m sig h signature key z v) :
    VerifyLinks post.mem := by
  obtain ⟨⟨_, _, _, _, _, _, entry⟩, _, _, link, _⟩ := call
  rw [entry.top] at link
  have ret : readLE v.mem (equalFrame + 464) 8 = btcdAMD64DispatchOpcodeBase + 1541 := link
  obtain ⟨_, _, _, _, _, _, _, _, mem, _⟩ := seen
  unfold VerifyLinks
  have keep (k : Word) (lo : 456 ≤ k.toNat) (hi : k.toNat ≤ 504) :
      readLE post.mem (equalFrame + k) 8 = readLE s.mem (equalFrame + k) 8 := by
    have whole := show RV64.Span (RV64.EngineWitness.prior 0) equalFrame 512 from
      priorSpan (by decide)
    apply place.lower enc
    · simpa using whole.field k.toNat 8 (by omega)
    apply DisjointRead.atOffsets
    intro j
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have base : (288 : Word).toNat = 288 := by decide
    omega
  simp (disch := decide) only [keep]
  rw [mem]
  simp (disch := exact separate (by decide) (by decide) (by decide))
    only [comparedMemory, nippedWith, beforeSecond, equalSpill, beforeFirst, equalSaved,
      verifySaved, DisjointRead.read_store, readLE_store64, ret, entry.receiver, entry.bp,
      entry.op, and_self]

/-- The client must call the allocator exactly on a digest match.
The branch decision is a consequence of the linked comparison. -/
theorem ComparisonAt.encodeIn
    (test : ComparisonAt sig h signature key v s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig pk))
    (prior : Core.Heap.Preserved live old 296 m v.mem)
    (code : EqualCode v.mem) :
    ∃ t, Encoded (decide (Hash160.hash160 key.data = h)) s t := by
  obtain ⟨seen, _, _, same⟩ := test
  by_cases hit : Hash160.hash160 key.data = h
  · rw [decide_eq_true hit]
    exact seen.oneIn code ok prior (same.mpr hit)
  rw [decide_eq_false hit]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, values⟩ := id seen
  exact seen.empty code (values.resolve_right (mt same.mp hit))

/-- The original loader supplies the same reads on zero-filled memory. -/
theorem ComparisonAt.encode
    (test : ComparisonAt sig h signature key v s)
    (ok : Segment.ordered 0 (DigestLayout.parts i count sig pk) = true)
    (prior : Core.Heap.Preserved live old 296 (DigestLayout.memory i count sig pk) v.mem)
    (code : EqualCode v.mem) :
    ∃ t, Encoded (decide (Hash160.hash160 key.data = h)) s t :=
  ComparisonAt.encodeIn test (.stock ok) prior code

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
