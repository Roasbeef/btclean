import BtcLean.Impl.ISA.RV64.StackCopyEmptySlot

/-!
  # Relocating existing RV64 stack elements before an empty item

  Only the header array grows. The relocation loop copies each
  existing triple of pointers, leaving the new null triple intact.

  Checked claims:
  * The sole allocation requests twice the size of the old array.
  * At the release branch every earlier item retains its index.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Payload (bufferLive)
open Eval.Numeric (ViaNew)

set_option maxRecDepth 8192

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base sp guard canary old dest : Word} {count : Nat}
  {m : Memory} {r : Nat → Word} {s t : State}

/-- A single call to operator new precedes the checked relocation. -/
def NullMove (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp old dest : Word) (count : Nat) (s t : State) : Prop :=
  ∃ first, ViaNew p (beforeMove live old count) response (base + 0x25ae10) (base + 446)
    sp (word (48 * count)) dest s first ∧ CheckedTrace p first t ∧ t.pc = base + 230

/-- A full array gains an occupied null slot after all the old entries.
The array allocation and relocation preserve the caller's live reads. -/
theorem relocateNull (env : GrowthInputs p live m r base sp guard canary old count)
    (source : readLE m (r 12 + 8) 8 = readLE m (r 12) 8)
    (header : GrowRuntime p (beforeMove live old count) response base sp count ⟨base, r, m⟩) :
    ∃ dest t, NullMove p live response base sp old dest count ⟨base, r, m⟩ t ∧
      Heap.Fresh (beforeMove live old count) p.readable p.writable 0 0 dest (48 * count) ∧
      Rearranged live base sp guard canary old dest 0 count r m [] t := by
  obtain ⟨rs, heap, path, array, saved, kept, held⟩ := reserveArray env header
  obtain ⟨pos, bound⟩ := env.depth
  have prior : Heap.Preserved live sp 112 m heap :=
    fun _ _ h gap => kept _ _ (beforeMove_prior h) gap
  have input : readLE heap (r 12 + 8) 8 = readLE heap (r 12) 8 := by
    obtain ⟨span, _, _, gap, _⟩ := env.source
    have first : Span live (r 12) 8 := by simpa using span.field 0 8 (by decide)
    erw [prior _ _ (span.field 8 8 (by decide)) (gap.field 8 8 (by decide)),
      prior _ _ first (by simpa using gap.field 0 8 (by decide))]
    exact source
  have distinct : old ≠ old + word (24 * count) := by
    simpa [word] using mt (Relocated.sameSlot old pos.le (bound.trans (by decide))).mp pos.ne
  obtain ⟨write, align⟩ := growthSlot array pos
  have mapped := (env.code.after prior).mapped
  obtain ⟨⟨pc, next, mem⟩, trace, loc, moving, writes, empty⟩ :=
    beginNullMove mapped env.source.2.1 env.source.2.2.1 write align input distinct
      held rfl (BitVec.add_comm _ _) env.exec
  dsimp only at loc moving writes empty
  subst pc
  let dest := rs 10
  have start : Relocated mem mem old dest 0 :=
    ⟨fun _ _ _ => rfl, fun j hj => by omega⟩
  have oldLive := bufferLive env.array
  have smaller : Span p.writable dest (24 * count) := by
    simpa using array.2.1.field 0 (24 * count) (by omega)
  have apart : DisjointRead dest (24 * count) old (24 * count) :=
    fun j hj => le_trans (by omega) (array.apart oldLive j hj)
  have sa : old.toNat % 8 = 0 := by have := env.array.2.2.1; omega
  have fa : dest.toNat % 8 = 0 := by unfold dest; have := array.2.2.1; omega
  obtain ⟨w, run, stop, done, result⟩ := relocate (trace.mapped mapped env.exec.2) env.exec
    env.array.1.2.1 sa smaller fa apart (bound.trans (by decide)) pos start
    (by simpa [word] using moving)
  have same (a : Word) (k : Nat) (span : Span (beforeMove live old count) a k) :
      readLE w.mem a k = readLE heap a k :=
    (result.1 _ _ (fun j hj => le_trans (by omega) (array.apart span j hj))).trans
      (writes _ _ ((array.apart span).storeField (24 * count) 24 (by omega)))
  refine ⟨dest, w, ⟨_, path, trace.trans run, stop⟩, array, stop, done, ?_,
    (fun a k span safe => (same _ _ (beforeMove_prior span)).trans (prior a k span safe)),
    ⟨?_, by simp⟩, ?_⟩
  · have wordAt (off : Word) (hi : off.toNat + 8 ≤ 112) :
        readLE w.mem (sp + off) 8 = readLE heap (sp + off) 8 :=
      same _ _ (beforeMove_prior (by simpa using env.frame.1.field off.toNat 8 hi))
    simp (disch := decide) only [Saved, wordAt]
    exact saved
  · have outside : DisjointRead dest (24 * count) (dest + word (24 * count)) 24 := by
      intro j hj
      rw [BitVec.add_assoc, BitVec.add_comm dest, BitVec.add_sub_cancel,
        word, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    exact empty.after fun j hj => result.1 _ _ (outside.field j 8 hj)
  · intro j hj a b c entry
    have slot := oldLive.field (24 * j) 24 (by omega)
    have safe := (env.array.apart env.frame.1).flip.field (24 * j) 24 (by omega)
    have gap := (array.apart oldLive).storeField (24 * count) 24 (by omega)
    exact result.2 j hj a b c (entry.after fun i hi =>
      (writes _ _ ((gap.field (24 * j) 24 (by omega)).field i 8 hi)).trans
        (kept _ _ (slot.field i 8 hi) (safe.field i 8 hi)))

end BtcLean.Impl.ISA.RV64.StackCopy
