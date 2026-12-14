import BtcLean.Impl.ISA.RV64.EvalPayloadExcessReport

/-!
  # The failed RV64 depth check preserves the stack

  Checked claims:
  * The optional status, all 1001 items and the array survive the reader release.
  * Private frames and status writes are excluded from external reads.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Excess

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Verify (report)
open Sequence
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}


/-- The size report preserves reads outside the optional status. -/
theorem reportRead {err : Word} (away : err ≠ 0 → DisjointRead err 4 a k) :
    readLE (report heap err 7) a k = readLE heap a k := by
  by_cases absent : err = 0
  · rw [report, ite_eq_left absent]
  rw [report, ite_eq_right absent, (away absent).read_store]

/-- Both alternate cursors remain zero on the depth-error branch.
The main stack already includes the newly appended data. -/
structure AtError (p : Permissions) (live : Word → Prop) (base sp guard canary stop : Word)
    (r : Nat → Word) (m : Memory) (items : Items) (array buf : Word)
    (cap : Nat) (cursor : Word) (s : State) : Prop where
  /-- The position still counts the preceding 1000 complete iterations. -/
  regs : Registers r sp stop 1000 s.regs
  /-- The interpreter frame remains intact. -/
  frame : Stable p live base sp guard canary r m s.mem
  /-- All slots, payloads and reader storage are present. -/
  stack : Store p live s.mem (r 10) items array 1024 buf cap
  /-- The last checked insertion exceeded the depth limit. -/
  depth : items.length = 1001
  /-- The temporary allocation retains its capacity. -/
  vector : ∃ last, Output.Header s.mem (sp + 312) buf last (buf + word cap)
  /-- The reader has advanced past the excess push. -/
  cur : readLE s.mem (sp + 208) 8 = cursor
  /-- Every live image remains loaded. -/
  images : Images p live m s.mem
  /-- The alternate stack has a null begin pointer. -/
  alt : s.regs 26 = 0
  /-- The alternate stack has a null end pointer. -/
  last : s.regs 25 = 0

/-- The status write and reader release keep the whole header
array and every occupied payload intact. -/
private theorem keptItems
    (store : Store p live heap (r 10) items array count buf cap)
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (keep : Tokenizer.Keeps (Sequence.retained live sp items array count)
      (report heap (r 16) 7) out) :
    Appended p live out array count items := by
  obtain ⟨contents, owned, slots⟩ := store.contents
  have same (a : Word) (k : Nat) (span : Span (protect live items array count) a k)
      (gap : ∀ b n, Span live b n → DisjointRead b n a k) :
      readLE out a k = readLE heap a k := by
    have low := gap _ _ copy.copy.frame
    have active : Span (Sequence.retained live sp items array count) a k :=
      ⟨span.1, fun i hi => ⟨span.2 i hi, low i hi⟩⟩
    exact (keep.read active).trans (reportRead fun nz => gap _ _ (copy.reserved.status nz).1)
  refine ⟨contents.after (StackItems.headersOfReads ?_) (owned.protectedReads ?_), owned, slots⟩
  · intro i k fit
    have bound := fit.trans (Nat.mul_le_mul_left 24 store.fits)
    exact same _ _ ((StackItems.regionSpan _ slots.2.1.1).field i k bound)
      fun _ _ span => (slots.apart (StackItems.prior _ span)).flip.field i k bound
  exact fun _ _ span => same _ _ (span.mono fun _ hx => .inl hx)

/-- The status and stack remain visible after the return, while all
other caller reads outside the temporary frames are unchanged. -/
theorem AtError.returned
    (state : AtError p live base sp guard canary stop r m items array buf cap cursor s)
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (status : r 16 ≠ 0 → DisjointRead (sp + -112) 112 (r 16) 4)
    (pc : t.pc = r 1) (abi : GetOp.Restored r t.regs) (no : t.regs 10 = 0)
    (keep : Tokenizer.Keeps (Sequence.retained live sp items array 1024)
      (report s.mem (r 16) 7) t.mem) :
    Failed p live r sp array items m t := by
  have stack := retainedCaller items array 1024 copy.copy.stackVec.1 copy.copy.stackVec.2.2.2.2
  refine ⟨pc, abi, no, ?_, state.depth,
    state.stack.header.after (fun i hi => (keep.read (stack.field i 8 hi)).trans
      (reportRead (fun nz => (copy.reserved.status nz).2.field i 8 hi))),
    keptItems state.stack copy keep, ?_⟩
  · intro nz
    rw [keep.read (retainedCaller _ _ _ (copy.reserved.status nz).1 (status nz)), report,
      ite_eq_right nz, readLE_store32]
    rfl
  intro a k span low high obj gap
  rw [keep.read (retainedCaller _ _ _ span low), reportRead gap,
    state.frame.prior _ _ span low high obj]
  exact (clearError_read (m := pending r m) gap).symm

end BtcLean.Impl.ISA.RV64.Eval.Payload.Excess
