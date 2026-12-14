import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceInsert

/-!
  # The checked RV64 push sequence path

  Checked claims:
  * A path contains the first insertion and one checked read and insertion per extension.
  * All claimed code is still mapped after the final release.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

/-- A vertex of a checked interpreter path. The heap data associated
with the machine state determine which allocations the next call may
release and which spans must remain live. -/
structure Point where
  /-- Occupied stack slots in chronological order. -/
  items : Items
  /-- The header array. -/
  array : Word
  /-- Capacity of the array in slots. -/
  count : Nat
  /-- The temporary reader allocation. -/
  buf : Word
  /-- Capacity of the temporary reader in bytes. -/
  cap : Nat
  /-- The reached architectural state. -/
  state : State

/-- Every subsequent push passes through a reader return and a checked
insertion, carrying the new reader capacity into the next iteration. -/
def Edge (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp : Word) (x y : Point) : Prop :=
  ∃ ptr bytes t, x.state.pc = base + 372 ∧
    Read p (protect live x.items x.array x.count) response base sp x.buf x.cap y.buf
      (List.length bytes) x.state t ∧ t.pc = base + 400 ∧
    Place p (retain live x.items y.buf (max x.cap bytes.length)) response base fn
      x.array y.array y.buf ptr x.items.length x.count y.count bytes.length t y.state ∧
    y.items = x.items ++ [(ptr, bytes)] ∧ y.cap = max x.cap bytes.length

/-- A nonempty prefix of the linked interpreter run. The first
iteration initializes the reader and stack. Each edge retains
earlier payloads while replacing either or both backing arrays. -/
def Reached (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp : Word) (s : State) (items : Items) (array : Word) (count : Nat)
    (buf : Word) (cap : Nat) (t : State) : Prop :=
  ∃ src old ptr bytes entry copied loop,
    Allocated p live response base sp src (List.length bytes) s entry ∧
    Insertion p live response base fn sp src old ptr bytes.length entry copied ∧
    CheckedTrace p copied loop ∧
    Relation.ReflTransGen (Edge p live response base fn sp)
      ⟨[(ptr, bytes)], old, 1, src, bytes.length, loop⟩ ⟨items, array, count, buf, cap, t⟩

/-- An actual read and checked insertion extend the linked prefix. -/
theorem Reached.next {old : Word} {capacity : Nat}
    (prefixRun : Reached p live response base fn sp s items old count buf cap t)
    (loop : t.pc = base + 372)
    (read : Read p (protect live items old count) response base sp buf cap dest bytes.length t u)
    (returned : u.pc = base + 400)
    (push : Place p (retain live items dest (max cap bytes.length)) response base fn
      old array dest ptr items.length count capacity bytes.length u v) :
    Reached p live response base fn sp s (items ++ [(ptr, bytes)]) array capacity dest
      (max cap bytes.length) v := by
  obtain ⟨_, _, _, _, _, _, _, first, copy, trace, path⟩ := prefixRun
  exact ⟨_, _, _, _, _, _, _, first, copy, trace,
    path.tail ⟨ptr, bytes, u, loop, read, returned, push, rfl, rfl⟩⟩

private theorem mappedAfter {x y : Point} {code : Array (BitVec 8)}
    (path : Relation.ReflTransGen (Edge p live response base fn sp) x y)
    (image : Text.Mapped a code x.state.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) : Text.Mapped a code y.state.mem := by
  induction path with
  | refl => exact image
  | tail _ step ih =>
    obtain ⟨_, _, _, _, read, _, push, _, _⟩ := step
    exact push.mapped (read.mapped ih ex (protectSpan span)) ex (retainedSpan span)

/-- The original live executable images remain mapped throughout the loop. -/
theorem Reached.mapped {code : Array (BitVec 8)}
    (path : Reached p live response base fn sp s items array count buf cap t)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) : Text.Mapped a code t.mem := by
  obtain ⟨_, _, _, _, _, _, _, first, copy, trace, run⟩ := path
  unfold Allocated at first
  exact mappedAfter run (trace.mapped (copy.mapped (first.mapped image ex span) ex span) ex.2)
    ex span

/-- Release retires the entire reader allocation and the 112 bytes
temporarily used by the reader and stack-copy helpers. -/
def retained (live : Word → Prop) (sp : Word) (items : Items)
    (array : Word) (count : Nat) (x : Word) : Prop :=
  protect live items array count x ∧ 112 ≤ (x - (sp + -112)).toNat

/-- Live caller spans outside the retired helper frame survive deletion. -/
theorem retainedCaller (items : Items) (array : Word) (count : Nat)
    (span : Span live a n) (gap : DisjointRead (sp + -112) 112 a n) :
    Span (retained live sp items array count) a n :=
  ⟨span.1, fun i hi => ⟨(protectSpan span).2 i hi, gap i hi⟩⟩

/-- Neither the old helper frame nor the reader storage is protected
at the final release, regardless of the last token's length. -/
theorem Store.free (store : Store p live heap a items array count buf cap)
    (frame : Span live (sp + -112) 112) :
    Span (fun x => ¬retained live sp items array count x) buf cap ∧
    Span (fun x => ¬retained live sp items array count x) (sp + -112) 112 := by
  refine ⟨store.reader.1.2.2.mono fun _ h kept => h kept.1, frame.1, ?_⟩
  intro i hi h
  have low := h.2
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at low
  omega

/-- The loop reaches balanced cleanup and releases the reader at
capacity, before executing the linked interpreter epilogue. -/
def Run (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp : Word) (s : State) (array : Word) (count : Nat) (items : Items)
    (t : State) : Prop :=
  let base := bias + coreRV64EvalScriptBase
  ∃ buf cap last, Reached p live response base fn sp s items array count buf cap last ∧
    last.pc = base + 11122 ∧
    ViaDelete p (retained live sp items array count) response base sp buf cap last t

/-- The interpreter and final delete preserve every caller image
outside the retired frame, including the verifier continuation. -/
theorem Run.mapped {code : Array (BitVec 8)}
    (path : Run p live response bias fn sp s array count items t)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) (low : DisjointRead (sp + -112) 112 a code.size) :
    Text.Mapped a code t.mem := by
  obtain ⟨_, _, _, prefixRun, _, _, request, _, resume⟩ := path
  have before := request.1.mapped (prefixRun.mapped image ex span) ex.2
  exact resume.2.2.mapped (retainedCaller _ _ _ span low) before

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
