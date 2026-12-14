import BtcLean.Impl.ISA.X86.EvalPayloadSequenceRuntime

/-!
  # The first x86-64 push reaches the common loop checkpoint

  A null stack first acquires a single vector and payload. The
  reader still has its own allocation. The checked copy return and
  first depth test put the interpreter at +723 with position zero.

  Checked claims:
  * The helper leaves the reader and first stack item disjoint.
  * The first successful depth check preserves the caller and script.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

open StackCopy (DataAllocation beforeMove bothArrays)
open StackItems (Items Owned withItems withRegion Contents)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn sp low fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}

variable {suffix : List UInt8} {start loop call : State} {finish cursor : Word}

namespace Sequence

private theorem singleton (reader : DataAllocation live p buf bytes.length)
    (slots : StackMove.Allocation (withBuffer live buf bytes.length) p array)
    (payload : DataAllocation (StackCopy.withHeader (withBuffer live buf bytes.length) array)
      p ptr bytes.length)
    (pos : 0 < bytes.length)
    (item : Output.Holds out array ptr (ptr + word bytes.length) bytes) :
    Stack p live out array 1 [(ptr, bytes)] buf bytes.length := by
  refine Stack.inserted ⟨?_, ?_⟩ reader (by simp) (by simp)
  · intro i hi
    obtain rfl : i = 0 := by simpa using hi
    simpa [word] using item
  have first : Owned (withBuffer live buf bytes.length) (GetOp.UserPermit p.readable)
      (GetOp.UserPermit p.writable) [] := Owned.nil
  apply first.appendWithArray (n := 24) pos
  · rw [StackItems.withItems_nil]; exact slots
  rw [StackItems.withItems_nil]; exact payload

/-- The first complete reader and stack copy leave the interpreter at
the common loop checkpoint, with one allocated item and position zero. -/
theorem firstPoint
    (env : Inputs p live m r base sp low fs err canary data k)
    (text : Mapped base coreAMD64EvalScript m) (off : (r 2).truncate 32 &&& 64 = 0)
    (pos : 0 < token.data.length)
    (first : Allocated p live response base sp low buf token.data.length ⟨base, r, f, m, fs⟩ s)
    (setup : Ready p live base sp low fs err canary ret data stop buf token r m s)
    (facts : SavedLoop r sp s.mem)
    (calls : Insertion p live response base fn low buf array ptr token.data.length s t)
    (alloc : StackMove.Allocation (withBuffer live buf token.data.length) p array)
    (storage : DataAllocation (StackCopy.withHeader (withBuffer live buf token.data.length) array)
      p ptr token.data.length)
    (filled : StackCopy.Filled (withBuffer live buf token.data.length) s.regs
      (low + 16) fs array ptr s.mem token.data t) :
    ∃ u, CheckedTrace p t u ∧
      Point p live r m low sp fs err ret stop array 1 [(ptr, token.data)] buf token.data.length
        (base + 723) (data + word token.byteSize) 0 token.data u := by
  obtain ⟨_, _, rsp, link, bp, stack, dst, _, src, obj, depth, active, last, cursor, _, reader,
      vec, _, prior, before, exit, kept⟩ := setup
  obtain ⟨⟨count, position⟩, refs, policy, savedStack, ver⟩ := facts
  obtain ⟨pc, regs, flags, out, seg⟩ := t
  obtain ⟨addr, tls, restored, header, item, keep⟩ := filled
  dsimp only at addr tls restored header item keep
  rw [rsp, link] at addr
  subst pc seg
  rw [dst] at header keep
  rw [src] at vec
  have copy : Copied live low (r 7) s.mem out :=
    fun a n span => keep a n (span.mono (fun _ h => .inl h))
  have slot := copy.slot env.reserved env.copy.depth
  have init := kept.slot env.reserved env.copy.depth
  have top : regs 4 = sp := by rw [restored.1, rsp, env.copy.depth, BitVec.add_assoc]; rfl
  have enabled := (congrArg (BitVec.truncate 32) (slot 112#64 4 (by decide))).trans active
  unfold Allocated at first
  have frame : Frame p live r m low sp fs err ret stop out := by
    refine ⟨savedAfter env exit kept copy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (disch := decide) only [References, slot]
      exact refs
    · rw [slot _ _ (by decide), depth]
    · rw [slot _ _ (by decide), count]
    · rw [slot _ _ (by decide), policy, off]
    · rw [slot _ _ (by decide), last]
    · rw [slot _ _ (by decide), init _ _ (by decide) (by decide) (by decide), exit.slot]
    · rw [slot _ _ (by decide), savedStack]
    · rw [slot _ _ (by decide), ver]
    · rw [slot _ _ (by decide), init _ _ (by decide) (by decide) (by decide), exit.one]
    · rw [slot _ _ (by decide), init _ _ (by decide) (by decide) (by decide), exit.alt]
    · rw [slot _ _ (by decide), init _ _ (by decide) (by decide) (by decide), exit.last]
    · intro a n region apart
      exact (copy _ _ region.1 (region.2.1.storeField 16 112 (by decide)) region.2.2).trans
        ((kept.external region.1 region.2.1 apart).trans (before _ _ apart))
    exact fun image ex span =>
      calls.mapped (first.mapped image ex (env.liveText span ex)) ex span
  obtain ⟨_, u, path, site, thread, ⟨cur, fp, script⟩, same⟩ :=
    Eval.Copy.copiedAt (f := flags) (fs := fs)
      (frame.mapped text exit.exec env.reserved.image) exit.exec exit.access exit.write
      frame.alt frame.endAlt top (restored.2.2.1.trans bp) (restored.2.1.trans stack)
      env.copy.output.2.1 header enabled
  refine ⟨u, path, site, thread, ⟨cur, fp, script.trans (restored.2.2.2.1.trans obj)⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [same]
  · exact frame
  · exact singleton reader alloc storage pos item
  · exact header
  · exact copiedReader env reader vec keep
  · exact (slot _ _ (by decide)).trans cursor
  · rw [slot _ _ (by decide), position]; rfl
  exact enabled

end Sequence

end BtcLean.Impl.ISA.X86.Eval.Payload
