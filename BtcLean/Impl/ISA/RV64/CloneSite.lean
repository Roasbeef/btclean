import BtcLean.Impl.ISA.RV64.CloneBlock

/-!
  # The surroundings of one RV64 shallowCopyTx call

  Checked claims:
  * The entry condition gives the facts that hold at every later point.
  * The frame stays among the bytes that an allocation leaves alone.
-/

namespace BtcLean.Impl.ISA.RV64.Clone

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {c : Call} {m heap out : Memory} {spent more n k : Nat}
  {a b x : Word} {s : State}

/-- The facts of the entry that hold at every later point. -/
structure Site (p : Permissions) (H : GoHeap) (c : Call) (m heap : Memory) : Prop where
  /-- The code is loaded. -/
  code : ∀ t ∈ texts, Mapped t.1 t.2 heap
  /-- The descriptors are loaded. -/
  types : ∀ t ∈ types, Mapped t.1 t.2 heap
  /-- The write barrier is off. -/
  barrier : readLE heap btcdRV64Barrier 4 = 0

private theorem code_off (entry : Entry p H c s) {t : Word × Array (BitVec 8)} (mem : t ∈ texts)
    {i : Nat} (hi : i < t.2.size) : 232 ≤ (t.1 + word i - c.sp).toNat ∧
      8 ≤ (t.1 + word i - (c.sp + 240)).toNat := by
  have text := (entry.code t mem).1.2
  exact ⟨Deletion.codeApart (⟨by have := entry.write.1; omega,
    fun i hi => entry.write.2 i (by omega)⟩ : Span p.writable c.sp 232) text i hi,
    Deletion.codeApart (entry.write.field 240 8 (by decide)) text i hi⟩

/-- They survive every step. -/
theorem Entry.site (entry : Entry p H c s) (still : Still H c spent s.mem heap) :
    Site p H c s.mem heap where
  code t mem i hi := by
    obtain ⟨_, safe, image⟩ := entry.code t mem
    obtain ⟨low, high⟩ := code_off entry mem hi
    exact (still.kept _ (safe.2 i hi) low high).trans (image i hi)
  types t mem i hi := by
    obtain ⟨input, image⟩ := entry.types t mem
    exact (still.byte (input.2 i hi)).trans (image i hi)
  barrier := (still.read entry.barrier.1).trans entry.barrier.2

/-- The frame stays among the bytes that an allocation leaves alone. -/
theorem Entry.held (entry : Entry p H c s) {i : Nat} (hi : i < 248)
    (still : Still H c spent s.mem heap) : H.Safe c.sp heap (c.sp + word i) :=
  (entry.area.2 i hi).grown still.grown

end BtcLean.Impl.ISA.RV64.Clone
