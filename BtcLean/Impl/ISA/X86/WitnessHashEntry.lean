import BtcLean.Impl.ISA.X86.EvalLegacyLocals
import BtcLean.Impl.ISA.X86.EvalLegacyCount
import BtcLean.Impl.ISA.X86.EvalLegacyLeave
import BtcLean.Impl.ISA.X86.WitnessHashFrame

/-!
  # Entry to the BIP143 path of x86-64 SignatureHash

  Every signature version shares the prologue. The routine saves six
  registers, copies four arguments and the stack guard to its frame
  and checks the input index. A signature version of one then selects
  the BIP143 path.

  Checked claims:
  * The path from the entry reaches the BIP143 block for each index
    that names an input.
  * The saved registers, the result pointer, the hash type and the
    guard read back from their slots after any write that avoids them.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open LegacyHash (inputCount spills locals)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs tx : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {i n : Nat}

/-- An index of an existing input and version one reach the BIP143 block. -/
theorem versionTest (code : Mapped here coreAMD64SignatureHash m)
    (ex : UserSpan p.executable here coreAMD64SignatureHash.size)
    (arg : r 15 = tx) (idx : r 14 = word i)
    (inv : r 6 = 5675921253449092805) (version : r 1 = 1)
    (header : UserSpan p.readable tx 16)
    (gap : (readLE m (tx + 8) 8).toNat = (readLE m tx 8).toNat + 104 * n)
    (small : n ≤ 2 ^ 15) (valid : i < n) :
    CheckedArrives p ⟨here + 87, r, f, m, fs⟩ (fun t =>
      t.pc = here + 1296#64 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = r 4 ∧ t.regs 15 = tx ∧ t.regs 14 = word i ∧ t.regs 3 = r 3 ∧
      t.regs 9 = r 9 ∧ t.regs 2 = r 2) := by
  have yes : (word i).toNat < (word n).toNat := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  x86_block code
  simp only [arg, idx, inv, addZero, zeroAdd, inputCount gap small, yes,
    decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨header.field 8 8 (by decide), ?_, ?_⟩
  · simpa using header.field 0 8 (by decide)
  x86_block code
  simp only [version]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, arg, idx, rfl, rfl, rfl⟩

/-- The frame after the prologue, from the registers at entry. -/
def framed (m : Memory) (sp fs : Word) (r : Nat → Word) : Memory :=
  locals (spills m sp r) sp (r 7) (((r 1).truncate 32).zeroExtend 64) (r 8)
    (readLE m (fs + 40) 8)

/-- The prologue writes only the frame. -/
theorem framed_changes (m : Memory) (sp fs : Word) (r : Nat → Word) :
    Changes (spots sp [(0#64, 792)]) m (framed m sp fs r) := by
  have mem : (sp, 792) ∈ spots sp [(0#64, 792)] := by simp [spots]
  exact (Changes.framed (LegacyHash.spills_frame m sp r) mem).trans
    (Changes.framed (LegacyHash.locals_frame _ sp _ _ _ _) mem)

/-- The slots written by the prologue. -/
def slots : List (Word × Nat) := [(24#64, 4), (44#64, 4), (48#64, 8), (728#64, 8), (744#64, 48)]

/-- The values that the return path and the preimage read from the frame. -/
structure Kept (m : Memory) (sp guard : Word) (r : Nat → Word) : Prop where
  /-- The full hash type. -/
  hashType : (readLE m (sp + 44#64) 4).truncate 32 = (r 8).truncate 32
  /-- The result pointer. -/
  dest : readLE m (sp + 48#64) 8 = r 7
  /-- The stack guard. -/
  guard : readLE m (sp + 728#64) 8 = guard
  /-- RBX. -/
  rbx : readLE m (sp + 744#64) 8 = r 3
  /-- RBP. -/
  rbp : readLE m (sp + 752#64) 8 = r 5
  /-- R12. -/
  r12 : readLE m (sp + 760#64) 8 = r 12
  /-- R13. -/
  r13 : readLE m (sp + 768#64) 8 = r 13
  /-- R14. -/
  r14 : readLE m (sp + 776#64) 8 = r 14
  /-- R15. -/
  r15 : readLE m (sp + 784#64) 8 = r 15

/-- The prologue stores the values that are read back later. -/
theorem framed_kept (m : Memory) (sp fs : Word) (r : Nat → Word) :
    Kept (framed m sp fs r) sp (readLE m (fs + 40) 8) r := by
  have low : (readLE (framed m sp fs r) (sp + 44) 4).truncate 32 = (r 8).truncate 32 ∧
      readLE (framed m sp fs r) (sp + 48) 8 = r 7 ∧
      readLE (framed m sp fs r) (sp + 728) 8 = readLE m (fs + 40) 8 := by
    simp (disch := decide) only [framed, locals, DisjointRead.read_field, Scan.read_eight,
      Btcd.RiscV.readLE_store32, and_self]
  have high : readLE (framed m sp fs r) (sp + 744) 8 = r 3 ∧
      readLE (framed m sp fs r) (sp + 752) 8 = r 5 ∧
      readLE (framed m sp fs r) (sp + 760) 8 = r 12 ∧
      readLE (framed m sp fs r) (sp + 768) 8 = r 13 ∧
      readLE (framed m sp fs r) (sp + 776) 8 = r 14 ∧
      readLE (framed m sp fs r) (sp + 784) 8 = r 15 := by
    simp (disch := decide) only [framed, locals, spills, DisjointRead.read_field,
      Scan.read_eight, and_self]
  exact ⟨low.1, low.2.1, low.2.2, high.1, high.2.1, high.2.2.1, high.2.2.2.1, high.2.2.2.2.1,
    high.2.2.2.2.2⟩

/-- Writes outside the slots preserve them. -/
theorem Kept.after {rs : List (Word × Nat)} {heap : Memory} {guard : Word}
    (h : Kept m sp guard r) (keep : Changes rs m heap)
    (gap : ∀ q ∈ slots, Clear rs (sp + q.1) q.2) : Kept heap sp guard r := by
  have at_ (o : Word) (k : Nat) (mem : (o, k) ∈ slots) :
      readLE heap (sp + o) k = readLE m (sp + o) k := keep.read (gap _ mem)
  have high : Clear rs (sp + 744#64) 48 := gap (744#64, 48) (by simp [slots])
  have save (q : Nat) (fit : q + 8 ≤ 48) :
      readLE heap (sp + 744#64 + BitVec.ofNat 64 q) 8 =
        readLE m (sp + 744#64 + BitVec.ofNat 64 q) 8 := keep.read (high.field q 8 fit)
  have s0 := save 0 (by decide)
  have s1 := save 8 (by decide)
  have s2 := save 16 (by decide)
  have s3 := save 24 (by decide)
  have s4 := save 32 (by decide)
  have s5 := save 40 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at s0 s1 s2 s3 s4 s5
  exact ⟨(congrArg (·.truncate 32) (at_ 44#64 4 (by simp [slots]))).trans h.hashType,
    (at_ 48#64 8 (by simp [slots])).trans h.dest, (at_ 728#64 8 (by simp [slots])).trans h.guard,
    s0.trans h.rbx, s1.trans h.rbp, s2.trans h.r12, s3.trans h.r13, s4.trans h.r14,
    s5.trans h.r15⟩

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
