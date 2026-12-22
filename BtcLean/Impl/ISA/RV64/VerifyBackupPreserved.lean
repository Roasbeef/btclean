import BtcLean.Impl.ISA.RV64.VerifyBackupContext

/-!
  # Preserving the saved RV64 stack during interpretation

  During the second invocation, the interpreter can replace the
  main vector and release its old storage. The verifier's selector
  and saved stack are outside the interpreter's writable fields.

  Checked claims:
  * The spill word, saved header and entire backup region survive the first copy.
  * The actual P2SH selection and both saved byte strings remain intact.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}
open VerifySequenceFixture (frames live bounded kept outside)
open VerifyWitness (low away fill)
open SequencePool (headers Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)

variable {sig pk : List UInt8} {flags : Flags} {tokens : List Script.Token}
  {array ptr address : Word} {capacity : Nat} {items : Items}
  {signature key : Script.Token}
open StackItems (withRegion withItems Owned)
open Eval.Payload.Sequence (protect retain)
open VerifySequencePool (access)
open SequencePool (reader payload Reserved)

variable {cap d count : Nat}

variable {left right : List UInt8}

/-- Every field of one allocated region keeps its previous value. -/
def KeepsRegion (m heap : Memory) (a : Word) (n : Nat) : Prop :=
  ∀ i k, i + k ≤ n → readLE heap (a + word i) k = readLE m (a + word i) k

/-- Each byte in a preserved region still has its previous value. -/
theorem KeepsRegion.byte (same : KeepsRegion m heap a n) {i : Nat} (hi : i < n) :
    heap (a + word i) = m (a + word i) := by
  have eq := same i 1 hi
  rw [readByte, readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The saved copy survives when the three header words and the
owned backup region keep their values. -/
theorem SavedPair.withHeader (h : SavedPair flags m left right)
    (small : left.length ≤ 520) (size : right.length ≤ 520)
    (header : ∀ i : Nat, i + 8 ≤ 24 →
      readLE heap (sp + 80 + word i) 8 = readLE m (sp + 80 + word i) 8)
    (store : KeepsRegion m heap backup 3072) :
    SavedPair flags heap left right := by
  unfold SavedPair at h ⊢
  split at h
  · rename_i enabled
    rw [ite_eq_left enabled]
    refine { h with
      header := h.header.after header
      entries := h.entries.after (StackItems.headersOfReads ?_) ?_ }
    · intro i k fit
      change i + k ≤ 48 at fit
      exact store i k (by omega)
    intro a data member i hi
    simp only [savedItems, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have addr : buffer backup + word i = backup + word (1024 + i) := by
        rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]
        rfl
      rw [addr]
      exact store.byte (by omega)
    · have addr : buffer (backup + 24) + word i = backup + word (2048 + i) := by
        rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]
        rfl
      rw [addr]
      exact store.byte (by omega)
  · rename_i disabled
    rw [ite_eq_right disabled]
    exact ⟨(header 0 (by decide)).trans h.1, (header 8 (by decide)).trans h.2.1,
      (header 16 (by decide)).trans h.2.2⟩

/-- A preserved saved header and backup region retain both signatures
and keys in their original slots, including every one-byte case. -/
theorem SavedPair.after (h : SavedPair flags m left right)
    (small : left.length ≤ 520) (size : right.length ≤ 520)
    (header : KeepsRegion m heap (sp + 80) 24) (store : KeepsRegion m heap backup 3072) :
    SavedPair flags heap left right := by
  exact h.withHeader small size (fun i hi => header i 8 hi) store

/-- The locking interpreter can replace the main vector without
overwriting the verifier's selector, saved header or saved entries. -/
theorem backupPreserved
    (call : EvalCall coreRV64VerifyScriptBase sp 0x6028 (registers flags) 328
      (registers flags 11) 344 s)
    (prior : Eval.Payload.CopiedReads lockLive s.regs (child sp) s.mem heap) :
    readLE heap (sp + 8) 8 = readLE s.mem (sp + 8) 8 ∧
      KeepsRegion s.mem heap (sp + 80) 24 ∧ KeepsRegion s.mem heap backup 3072 := by
  obtain ⟨_, _, dst, _, _, _, _, record, err, _⟩ := call
  have status : s.regs 16 = 0x4000 := err
  have slot : Span lockLive (sp + 8) 8 := (kept (by decide)).mono moreLive
  have head : Span lockLive (sp + 80) 24 := (kept (by decide)).mono moreLive
  have region : Span lockLive backup 3072 := StackItems.regionSpan live (by decide)
  have hold : ∀ a n, Span lockLive a n →
      DisjointRead (child sp + -112) 112 a n → DisjointRead (child sp) 1744 a n →
      DisjointRead (sp + 380) 4 a n → DisjointRead (sp + 377) 1 a n →
      DisjointRead 0x4000 4 a n → DisjointRead (sp + 56) 24 a n →
      KeepsRegion s.mem heap a n := by
    intro a n span lowGap frame pos mark error stack
    apply prior.field span lowGap
    · rw [Eval.Numeric.SeparateData, Eval.Outside, record, status]
      exact ⟨frame, pos, mark, fun _ => error⟩
    · rw [dst]
      exact stack
  refine ⟨?_, hold _ _ head ?_ ?_ ?_ ?_ ?_ ?_, hold _ _ region ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have field := hold _ _ slot (away (by decide)) (away (by decide))
      (away (by decide)) (away (by decide)) (away (by decide)) (away (by decide))
    exact field 0 8 (by decide)
  all_goals exact away (by decide)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
