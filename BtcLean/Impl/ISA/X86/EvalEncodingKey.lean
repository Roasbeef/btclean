import BtcLean.Impl.ISA.X86.EvalEncodingCall

/-!
  # The public-key encoding test with flags clear

  The enabled-policy branches would read the key or base version.
  Both masks are clear here, so the live key and version addresses
  remain untouched.

  Checked claims:
  * A 24-byte local reservation holds the saved guard at offset 8.
  * The linked helper returns one while preserving all saved registers.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Encoding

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

/-- With zero flags the two mask tests skip both encoding branches
and put one in ESI for the common success epilogue. -/
theorem keyFlags (code : Mapped base coreAMD64CheckPubKeyEncoding m)
    (ex : UserSpan p.executable base coreAMD64CheckPubKeyEncoding.size)
    (top : r 4 = sp + 24) (clear : r 6 = 0)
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
  rw [clear, ite_eq_left (by decide)]
  x86_block guard
  rw [clear, ite_eq_left (by decide)]
  refine ⟨(ex.2 96 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The guard protects the actual RET through the saved caller link.
The helper reports its successful result in EAX. -/
theorem keyReturn (code : Mapped base coreAMD64CheckPubKeyEncoding m)
    (ex : UserSpan p.executable base coreAMD64CheckPubKeyEncoding.size)
    (top : r 4 = sp) (ok : r 6 = 1) (read : UserSpan p.readable sp 32)
    (tls : UserSpan p.readable (fs + 40) 8)
    (same : readLE m (sp + 8) 8 = readLE m (fs + 40) 8)
    (valid : (readLE m (sp + 24) 8).toNat < 2 ^ 47) :
    Returns p ⟨base + 96, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (sp + 24) 8 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = sp + 32 ∧
      t.regs 0 = 1 ∧ ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → t.regs j = r j) := by
  change RunToRet (some p) _ _
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64CheckPubKeyEncoding.size) := Need.some.mpr ex
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
  rw [same, ite_eq_right (by simp)]
  x86_block code
  simp only [top, ok, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), valid, trivial, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end BtcLean.Impl.ISA.X86.Eval.Encoding
