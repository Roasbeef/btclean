import BtcLean.Impl.ISA.RV64.GoRuntimeGrow
import BtcLean.Impl.ISA.RV64.GoRuntimeLinkage
import BtcLean.Impl.ISA.RV64.TagHashRuns
import BtcLean.Impl.ISA.RV64.WireLinked
import BtcLean.Impl.ISA.RV64.WriteLinked

/-!
  # The linked writers and hash functions with the example library on RV64

  The proofs about signature hashes take facts about the wire writers, about the
  methods of bytes.Buffer, about TaggedHash and about HashB. If a memory holds the
  linked code, then the code proves these facts. The library serves only the Go
  runtime and the SHA-256 package.

  Checked claims:
  * Every run of the linked code of Write and WriteByte does what their callers need.
  * The same holds for the writers with a digest or a buffer, for binary.Write with
    an int64, for TaggedHash and for HashB.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

/-- The heap that one call takes at most if no message has more than `most` bytes. A linked
writer can make its buffer larger four times. -/
def fare (most : Nat) : Nat := 16 * most + 32804

variable {own : Library} {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop}
  {m : Memory} {depth fee most : Nat} {t : Word × Array (BitVec 8)}

/-- The allocator rounds a size up to words. -/
private theorem charge_le (n : Nat) : A.strict.charge n ≤ n + 7 := by
  change 8 * ((n + 7) / 8) ≤ n + 7
  omega

private theorem charge_eq (n : Nat) : A.strict.charge n = 8 * ((n + 7) / 8) := rfl

/-- The linked code of Write and WriteByte gives the facts that their callers need. -/
theorem Linkage.writes (l : Linkage p I m) (u : Usable p A) (small : most < 2 ^ 58)
    (deep : 256 ≤ depth) (price : 4 * most + 8199 ≤ fee) :
    WriteRuns p (library own p A) A.strict depth most fee I m :=
  BufferGrow.Needs.runs (d := 0)
    { texts := fun t mem => l.texts t (by simp only [linkedTexts, List.mem_append, mem, true_or])
      byte := l.constants _ (by simp [linkedConstants])
      quiet := l.quiet
      grows := grown u
      clears := clears u
      recovers := recovers
      makes := made u
      moves := moves u }
    (l.texts _ (by simp [linkedTexts])) (l.texts _ (by simp [linkedTexts])) deep small
    fun k le => by
      have := charge_le (A := A) k
      unfold rounded at le
      omega

/-- The code of the writers and the services that they use. -/
private theorem Linkage.hires (l : Linkage p I m) (u : Usable p A) :
    Wire.Writers p (library own p A) A.strict depth I m where
  writers t mem := l.texts t (by simp only [linkedTexts, List.mem_append, mem, true_or, or_true])
  code t mem := l.texts t (by
    have mem : t ∈ Wire.texts := List.mem_of_mem_tail mem
    simp only [linkedTexts, List.mem_append, mem, true_or, or_true])
  borrow t mem := l.texts t (by simp only [linkedTexts, List.mem_append, mem, true_or, or_true])
  defer t mem := l.texts t (by simp only [linkedTexts, List.mem_append, mem, true_or, or_true])
  pool := Runtime.pool u
  byte := l.constants _ (by simp [linkedConstants])
  cell := l.pool

/-- The linked code of the two writers for a digest gives the facts that their callers need. -/
theorem Linkage.wires (l : Linkage p I m) (u : Usable p A) (runs : Performs own p A.strict)
    (deep : 1184 ≤ depth) (price : 32 ≤ fee) :
    WireRuns p (library own p A) A.strict depth fee I m :=
  (l.hires (depth := 840) u).runs (sha u le_rfl runs (fee := 32) (by rw [charge_eq]))
    (l.texts _ (by simp [linkedTexts, Wire.texts])) (by omega) (by rw [charge_eq]; omega)

private theorem Linkage.loans (l : Linkage p I m) (u : Usable p A) (small : most < 2 ^ 58) :
    Wire.BufferLoans p (library own p A) A.strict 256 most (4 * most + 8199) I m where
  toWriters := l.hires u
  point := l.texts _ (by simp [linkedTexts])
  last := l.texts _ (by simp [linkedTexts])
  tags := ⟨fun t mem => l.texts t (by
      simp only [linkedTexts, List.mem_append, mem, true_or, or_true]), by
    simp only [Wire.tagTables, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    constructor <;> exact l.constants _ (by simp [linkedConstants])⟩
  unsigned := ⟨l.texts _ (by simp [linkedTexts, Wire.Integer.put]),
    l.constants _ (by simp [linkedConstants, Wire.Integer.type]), nofun⟩
  signed := ⟨l.texts _ (by simp [linkedTexts, Wire.Integer.put]),
    l.constants _ (by simp [linkedConstants, Wire.Integer.type]), by
      simp only [Wire.Integer.bounds, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
        implies_true, and_true]
      constructor <;> exact l.constants _ (by simp [linkedConstants])⟩
  maker := l.texts _ (by simp [linkedTexts, BufferGrow.texts])
  method := l.texts _ (by simp [linkedTexts])
  table := l.constants _ (by simp [linkedConstants])
  calls := l.writes u small le_rfl le_rfl

/-- The linked code of the writers for a buffer gives the facts that their callers need. -/
theorem Linkage.writers (l : Linkage p I m) (u : Usable p A) (small : most < 2 ^ 58)
    (deep : 600 ≤ depth) (price : fare most ≤ fee) :
    BufferRuns p (library own p A) A.strict depth most fee I m :=
  have large : 8 + 4 * (4 * most + 8199) ≤ fee ∧ 8 + (4 * most + 8199) ≤ fee := by
    unfold fare at price
    omega
  (l.loans u small).runs deep (by omega) large.1 large.2 (by omega)

/-- The linked binary.Write also writes an int64 to a buffer. -/
theorem Linkage.amounts (l : Linkage p I m) (u : Usable p A) (small : most < 2 ^ 58)
    (deep : 464 ≤ depth) (price : 4 * most + 8207 ≤ fee) :
    AmountRuns p (library own p A) A.strict depth most fee I m :=
  (l.loans u small).amounts ⟨l.texts _ (by simp [linkedTexts, Wire.Integer.put]),
    l.constants _ (by simp [linkedConstants, Wire.Integer.type]), nofun⟩ ⟨deep, by omega⟩ (by
      change 8 * ((8 + 7) / 8) + _ ≤ _
      omega)

/-- The linked TaggedHash gives the facts that its callers need. -/
theorem Linkage.tagged (l : Linkage p I m) (u : Usable p A) (runs : Performs own p A.strict)
    (small : most < 2 ^ 58) (deep : 1216 ≤ depth) (price : 64 ≤ fee) :
    TagRuns p (library own p A) A.strict depth most fee I m :=
  TagHash.Needs.runs (e := 840) (fee := 32)
    { code := fun t mem => l.texts t (by
        simp only [linkedTexts, List.mem_append, mem, true_or, or_true])
      sha := (sha u le_rfl runs (by rw [charge_eq])).toShaCalls
      makes := makes u
      moves := moves u
      looks := looks
      hash := l.constants _ (by simp [linkedConstants])
      type := l.constants _ (by simp [linkedConstants])
      cell := l.cell
      tags := l.tags
      zero := l.zero } (by omega) (by omega) (by rw [charge_eq]; omega) (by omega)

/-- The linked HashB gives the facts that its callers need. -/
theorem Linkage.digests (l : Linkage p I m) (u : Usable p A) (runs : Performs own p A.strict)
    (small : most < 2 ^ 58) (deep : 912 ≤ depth) (price : 32 ≤ fee) :
    HashBRuns p (library own p A) A.strict depth most fee I m :=
  HashB.Needs.runs (e := 840) (fee := 32)
    { code := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact l.texts _ (by simp [linkedTexts, TagHash.codes])
      sha := (sha u le_rfl runs (by rw [charge_eq])).toShaCalls
      make := arrays u
      type := l.constants _ (by simp [linkedConstants]) } (by omega) (by rw [charge_eq]; omega)
    (by omega)

end BtcLean.Impl.ISA.RV64.Runtime
