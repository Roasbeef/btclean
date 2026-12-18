import BtcLean.Impl.ISA.X86.EvalConsensusMask
import BtcLean.Impl.ISA.X86.EvalEncodingKey
import BtcLean.Impl.ISA.X86.EvalCheckerOutput

/-!
  # Consensus checks with policy disabled

  The verification word may enable any of the seven consensus
  checks. Neither STRICTENC nor NULLFAIL is among them.

  Checked claims:
  * The deletion and public-key checks follow their ordinary successors.
  * A negative checker result writes a false byte and proceeds.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Consensus


open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}
  {flags : Script.Flags}

/-- On a consensus argument the two mask tests skip both encoding branches
and put one in ESI for the common success epilogue. -/
theorem keyFlags (code : Mapped base coreAMD64CheckPubKeyEncoding m)
    (ex : UserSpan p.executable base coreAMD64CheckPubKeyEncoding.size)
    (top : r 4 = sp + 24) (clear : r 6 = argument flags)
    (tls : UserSpan p.readable (fs + 40) 8)
    (write : UserSpan p.writable (sp + 8) 8) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 96 ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp + 8) (readLE m (fs + 40) 8) ∧ t.regs 4 = sp ∧ t.regs 6 = 1 ∧
      ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → t.regs j = r j) := by
  x86_block code
  simp only [top, BitVec.add_sub_cancel, zeroAdd]
  refine ⟨tls, write, ?_⟩
  have guard := code.afterStore 8 (readLE m (fs + 40) 8) (Payload.textAway write ex)
  x86_block guard
  rw [clear, (masks flags).2.2.2.1, ite_eq_left (by decide)]
  x86_block guard
  rw [clear, (masks flags).2.2.1, ite_eq_left (by decide)]
  refine ⟨(ex.2 96 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- A zero deletion count jumps to the encoding call. With one
deletion and CONST_SCRIPTCODE disabled the second test reaches the same PC. -/
theorem deletionCount (code : Mapped base coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable base coreAMD64EvalCheckSig.size)
    (count : r 0 = word n) (bound : n ≤ 1) (clear : r 13 = argument flags) :
    CheckedArrives p ⟨base + 563, r, f, m, fs⟩ (fun t =>
      t.pc = base + 648 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs = r) := by
  x86_block code
  rw [count]
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · exact ⟨(ex.2 648 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (by decide +kernel)]
  x86_block code
  rw [clear, (masks flags).1]
  exact ⟨(ex.2 648 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

/-- A false checker return stores zero in the output slot. The consensus
argument skips NULLFAIL, and the encoding byte supplies one in EAX. -/
theorem negative (code : Mapped base coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable base coreAMD64EvalCheckSig.size)
    (top : r 4 = sp) (failed : r 0 = 0) (clear : r 13 = argument flags)
    (dst : r 15 = data) (write : UserSpan p.writable data 1)
    (read : UserSpan p.readable (sp + 8) 1)
    (away : DisjointRead data 1 (sp + 8) 1) (one : readLE m (sp + 8) 1 = 1) :
    CheckedArrives p ⟨base + 716, r, f, m, fs⟩ (fun t =>
      t.pc = base + 594 ∧ t.mem = storeLE 1 m data 0 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 0 = 1) := by
  x86_block code
  simp only [zeroAdd, addZero, failed, dst]
  refine ⟨write, ?_⟩
  have mapped := code.afterStore 1 0 (Payload.textAway write ex)
  x86_block mapped
  rw [failed, ite_eq_right (by decide)]
  x86_block mapped
  simp only [clear, top, zeroAdd, away.read_store, one]
  refine ⟨read, ?_⟩
  rw [(masks flags).2.1, ite_eq_left (by decide)]
  exact ⟨(ex.2 594 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, top, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Consensus
