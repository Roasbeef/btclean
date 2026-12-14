import BtcLean.Impl.ISA.RV64.EvalPayloadData
import BtcLean.Impl.ISA.RV64.EvalNops

/-!
  # RV64 loop inputs following a push

  The first push allocates one element and updates the stack header.
  A subsequent OP_NOP loop uses that memory as its starting point.

  Checked claims:
  * The execution-data writes are already visible outside both frames.
    Reusing the post-copy memory as the frame reference preserves them.
  * The NOP dispatch sees the same table, size factor and stack depth one.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Copy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload (CopiedReads)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap out saved : Memory}
  {r : Nat → Word} {base sp guard canary data stop fresh : Word}
  {s t : State} {response : State → Option State} {n : Nat}

/-- In addition to the push helper inputs, the two execution-data
fields must stay live, as must the reader and its script and the
displacement table used by OP_NOP. -/
structure Suffix (p : Permissions) (live : Word → Prop) (m : Memory)
    (r : Nat → Word) (base sp data : Word) (n : Nat) : Prop where
  /-- The code separator position remains live. -/
  position : Span live (r 15 + 36) 4
  /-- The initialization flag remains live. -/
  flag : Span live (r 15 + 33) 1
  /-- The allocation preserves the reader text. -/
  reader : Span live (base + 0xa50a) TokenizerImages.coreRV64GetOp.size
  /-- The original script header survives allocation and reader writes. -/
  object : Span live (r 11) 32 ∧ DisjointRead (sp + -112) 112 (r 11) 32 ∧
    DisjointRead (r 10) 24 (r 11) 32
  /-- The script bytes remain readable outside the updated stack header. -/
  script : Span live data n ∧ Span p.readable data n ∧ DisjointRead (r 10) 24 data n
  /-- The original dispatch and size constants are readable. -/
  inputs : NopInputs p m r base sp
  /-- The dispatch table lies outside the new header and stays live. -/
  table : Span live (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size ∧
    DisjointRead (r 10) 24 (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size

/-- A push that preserves live reads outside the stack header already
reflects the pending execution-data writes on every byte outside the
two frames. It can serve as the reference memory for later reads. -/
theorem Suffix.restartWith (extra : Suffix p live m r base sp data n)
    (separate : Outside r (r 10) 24)
    (status : r 16 ≠ 0 → Span live (r 16) 4 ∧ DisjointRead (r 16) 4 (r 10) 24)
    (prior : CopiedReads live r sp m heap) : AfterRead r heap heap sp := by
  intro a k low high
  induction k with
  | zero => rfl
  | succ k ih =>
    have same := ih (fun i hi => low i (by omega)) (fun i hi => high i (by omega))
    rw [readLE, readLE, same]
    let x := a + word k
    have byte {b : Word} {size : Nat} (span : Span live b size)
        (away : DisjointRead b size (r 10) 24) (hit : (x - b).toNat < size) :
        heap x = pending r m x := by
      have field : ∀ {y : Word} {j : Nat}, DisjointRead y j a (k + 1) → DisjointRead y j x 1 :=
        fun gap => gap.field k 1 (by omega)
      have eq : b + word (x - b).toNat = x := by
        rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have value := prior x 1 (eq ▸ span.field (x - b).toNat 1 (by omega))
        (field low) (field high) (eq ▸ away.flip.field (x - b).toNat 1 (by omega))
      rw [readByte, readByte] at value
      simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) value
    have stable : heap x = pending r heap x := by
      by_cases flag : (x - (r 15 + 33)).toNat < 1
      · exact (byte extra.flag separate.2.1 flag).trans
          (by simp only [pending, storeLE, ↓reduceIte, flag])
      by_cases pos : (x - (r 15 + 36)).toNat < 4
      · exact (byte extra.position separate.1 pos).trans
          (by simp only [pending, storeLE, ↓reduceIte, flag, pos])
      by_cases absent : r 16 = 0
      · simp only [pending, storeLE, ↓reduceIte, flag, pos, absent]
      by_cases hit : (x - r 16).toNat < 4
      · have h := status absent
        exact (byte h.1 h.2 hit).trans
          (by simp only [pending, storeLE, ↓reduceIte, flag, pos, absent, hit])
      simp only [pending, storeLE, ↓reduceIte, flag, pos, absent, hit]
    rw [show heap (a + BitVec.ofNat 64 k) = _ from stable]

/-- A copy that preserves live reads outside the stack header already
reflects the pending execution-data writes on every byte outside the
two frames. It can serve as the reference memory for later reads. -/
theorem Suffix.restart (extra : Suffix p live m r base sp data n)
    (env : Inputs p live m r base sp guard canary)
    (prior : CopiedReads live r sp m heap) : AfterRead r heap heap sp :=
  extra.restartWith env.separate env.reserved.status prior

/-- Immediately after the first push the linked constants are
intact and the main stack contains exactly one item. -/
theorem Suffix.nopInputsWith (extra : Suffix p live m r base sp data n)
    (factor : Span live (base + 0x2ab478#64) coreRV64InverseThree.size)
    (apart : DisjointRead (r 10) 24 (base + 0x2ab478#64) coreRV64InverseThree.size)
    (prior : CopiedReads live r sp m heap)
    (header : Output.Header heap (r 10) fresh (fresh + 24) (fresh + 24)) :
    NopInputs p heap r base sp := by
  have h := extra.inputs
  have mapped {a : Word} {code : Array (BitVec 8)} (ptr : Span live a code.size)
      (apart : DisjointRead (r 10) 24 a code.size)
      (safe : Numeric.SeparateData r sp a code.size ∧ DisjointRead (sp + -112) 112 a code.size)
      (old : Text.Mapped a code m) : Text.Mapped a code heap := by
    intro i hi
    have eq := prior.field ptr safe.2 safe.1 apart i 1 (by omega)
    rw [readByte, readByte] at eq
    apply Eq.trans _ (old i hi)
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  have addr : base + 460 + 0x2ab2ac#64 = base + 0x2ab478#64 := by
    rw [BitVec.add_assoc]
    rfl
  refine ⟨mapped extra.table.1 extra.table.2 h.tableSafe h.table, h.read, h.tableSafe,
    mapped ?_ ?_ h.invSafe h.inverse, h.invRead, h.invSafe, h.stack, h.aligned,
    h.stackSafe, fresh, 1, by decide, header.1, header.2.1⟩
  · rw [addr]
    exact factor
  · rw [addr]
    exact apart

/-- Immediately after the first stack copy the linked constants are
intact and the main stack contains exactly one item. -/
theorem Suffix.nopInputs (extra : Suffix p live m r base sp data n)
    (env : Inputs p live m r base sp guard canary)
    (prior : CopiedReads live r sp m heap)
    (header : Output.Header heap (r 10) fresh (fresh + 24) (fresh + 24)) :
    NopInputs p heap r base sp :=
  extra.nopInputsWith env.factor env.reserved.factor prior header

end BtcLean.Impl.ISA.RV64.Eval.Copy
