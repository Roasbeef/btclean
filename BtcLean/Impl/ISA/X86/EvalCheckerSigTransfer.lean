import BtcLean.Impl.ISA.X86.EvalCheckerSigHeader

/-!
  # Two copy paths for the x86-64 signature

  Signatures of one byte take two branches to a direct byte load and
  store. Every longer Script element selects the linked memmove stub.
  Its return value restores the destination pointer to RDI.

  Checked claims:
  * One byte is copied directly, reaching +299.
  * Lengths from 2 through 520 reach memmove with both pointers.
  * The +296 continuation moves the returned pointer into RDI.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs obj : Word}

/-- A single byte is loaded from the signature and stored in its own
allocation. The checker then reaches the endpoint update at +299. -/
theorem signatureByte
    (code : Mapped base coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable base coreAMD64CheckECDSASignature.size)
    (len : r 2 = 1) (read : UserSpan p.readable (r 6) 1)
    (write : UserSpan p.writable (r 7) 1) :
    CheckedArrives p ⟨base + 281, r, f, m, fs⟩ (fun t =>
      t.pc = base + 299 ∧ t.fsBase = fs ∧
      t.mem = storeLE 1 m (r 7) (readLE m (r 6) 1) ∧ t.regs 7 = r 7 ∧
      ∀ j, j ∈ [3, 4, 5, 12, 13, 14, 15] → t.regs j = r j) := by
  x86_block code
  rw [len, ite_eq_left (by decide)]
  x86_block code
  x86_block code
  simp only [zeroAdd, addZero]
  refine ⟨read, write, ?_⟩
  have saved := Eval.mapStore (v := readLE m (r 6) 1) code ex write
  x86_block saved
  refine ⟨(ex.2 299 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Every longer nonempty Script item reaches memmove with the source,
destination and count intact and a pushed link to +296. -/
theorem signatureMove {n : Nat}
    (code : Mapped coreAMD64CheckECDSASignatureBase coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable coreAMD64CheckECDSASignatureBase coreAMD64CheckECDSASignature.size)
    (len : r 2 = word n) (long : 1 < n) (bound : n ≤ 520)
    (write : UserSpan p.writable (r 4 - 8) 8) :
    CheckedArrives p ⟨coreAMD64CheckECDSASignatureBase + 281, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64MemmovePLTBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (r 4 - 8) (coreAMD64CheckECDSASignatureBase + 296) ∧
      t.regs 4 = r 4 - 8 ∧ t.regs 2 = word n ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧
      ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → t.regs j = r j) := by
  have more : ¬ decide ((word n).toInt ≤ (1 : Word).toInt) = true := by
    simp [word, BitVec.toInt]
    omega
  x86_block code
  rw [len, ite_eq_right more]
  x86_block code
  refine ⟨write, show coreAMD64MemmovePLTBase.toNat < 2 ^ 47 from by decide,
    _, .refl, rfl, rfl, rfl, rfl, len, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The memmove continuation copies the returned pointer to RDI and
leaves the endpoint and live checker registers unchanged. -/
theorem signatureMoved
    (code : Mapped base coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable base coreAMD64CheckECDSASignature.size) :
    CheckedArrives p ⟨base + 296, r, f, m, fs⟩ (fun t =>
      t.pc = base + 299 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 7 = r 0 ∧
      ∀ j, j ∈ [3, 4, 5, 12, 13, 14, 15] → t.regs j = r j) := by
  x86_block code 299
  refine ⟨(ex.2 299 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end BtcLean.Impl.ISA.X86.Eval.Checker
