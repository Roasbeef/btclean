import BtcLean.Impl.ISA.X86.EvalPayloadRuntime

/-!
  # The reader's nested call slots on x86-64

  The two saved words above the allocator link lie in the reader's
  private frame. The later copy helper uses a larger frame which
  includes all three words.

  Checked claims:
  * The call slots have the required permissions and alignment.
  * The allocator preserves the reader, interpreter, caller fields
    and linked runtime code.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

/-- The script, reader, heap helpers and caller frame remain available
for the initial read and the subsequent copy. -/
structure Inputs (p : Permissions) (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (base sp low fs err canary data : Word) (n : Nat) : Prop where
  /-- The interpreter and caller frame are protected. -/
  reserved : LiveExit live base sp (r 7) err
  /-- The copy helper reserves its code, stack, allocator, guard and destination. -/
  copy : Eval.Copy.Resources p live m (base + 1094) sp low (r 7) fs canary
  /-- The source bytes are readable and separate from the scratch area and stack. -/
  script : Numeric.Outside live low (r 7) data n
  /-- The reader can read the entire script. -/
  readable : UserSpan p.readable data n
  /-- The allocator preserves the reader. -/
  reader : Span live (base + 0xd3b0) coreAMD64GetOp.size
  /-- The caller supplies the same linked sized delete used by the reader. -/
  release : Span live (deletePC (base + 0xd3b0)) coreAMD64SizedDelete.size ∧
    Mapped (deletePC (base + 0xd3b0)) coreAMD64SizedDelete m ∧
    UserSpan p.executable (deletePC (base + 0xd3b0)) coreAMD64SizedDelete.size

/-- A permitted write cannot alias executable bytes. -/
theorem textAway (write : UserSpan p.writable sp k)
    (text : UserSpan p.executable a n) : DisjointRead sp k a n := by
  intro i hi
  by_contra! inside
  have bad := (write.2 _ inside).2
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm sp, BitVec.sub_add_cancel] at bad
  exact p.protectedCode _ (text.2 i hi).2 bad

/-- Code survives the allocator even though it can reuse two words. -/
theorem Inputs.liveText (h : Inputs p live m r base sp low fs err canary data n)
    (span : Span live a k) (ex : UserSpan p.executable a k) :
    Span (readerLive live low) a k :=
  readerSpan span (Output.narrow (textAway h.copy.write ex) (by decide))

/-- The interpreter and its caller link lie above all nested calls. -/
theorem above (top : sp = low + 136) : DisjointRead low 136 sp 1856 := by
  rw [top]
  intro i hi
  rw [BitVec.add_assoc, BitVec.add_comm low, BitVec.add_sub_cancel,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  change 136 ≤ (136 + i % 2 ^ 64) % 2 ^ 64
  omega

/-- The reader's allocation link lies sixteen bytes above the first
byte used by the later copy helper. -/
theorem bottom (top : sp = low + 136) : sp - 96 - 8 = low + 16 + 16 := by
  rw [top, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
  simp only [BitVec.add_assoc]
  rfl

/-- The reader's link, frame and nested call slot are live. -/
theorem Inputs.child (h : Inputs p live m r base sp low fs err canary data n) :
    Span (readerLive live low) (sp - 96 - 8) 104 := by
  rw [bottom h.copy.depth]
  exact readerSpan (h.copy.frame.field 16 104 (by decide)) (by
    simpa using DisjointRead.atOffsets (low + 16)
      (dst := 0) (width := 16) (src := 16) (count := 104) (by decide))

/-- The interpreter fields and its incoming link remain live. -/
theorem Inputs.parent (h : Inputs p live m r base sp low fs err canary data n) :
    Span (readerLive live low) sp 1856 :=
  readerSpan h.reserved.frame ((above h.copy.depth).storeField 16 16 (by decide))

/-- The insertion helper and reader call the same operator new. -/
theorem newAddress (base : Word) :
    base + 1094 + -0x677e6 + 0x33d460 = newPC (base + 0xd3b0) := by
  simp only [newPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- The saved caller data and linked helpers survive a checked prefix
which preserves the thread guard. -/
theorem Inputs.after (h : Inputs p live s.mem r base sp low fs err canary data n)
    (run : CheckedTrace p s t) (key : readLE t.mem (fs + 40) 8 = readLE s.mem (fs + 40) 8) :
    Inputs p live t.mem r base sp low fs err canary data n :=
  { h with copy := h.copy.after run key
           release := ⟨h.release.1, preserve run h.release.2.1 h.release.2.2, h.release.2.2⟩ }

/-- The operator new call has the required alignment and all three
words of its spill and return area are readable and writable. -/
theorem Inputs.buffer (h : Inputs p live m r base sp low fs err canary data n)
    (read : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (reader : Reader p m base sp fs data n) :
    GetOp.BufferAccess p (base + 0xd3b0) (sp - 96) (sp + 288#64) := by
  refine ⟨reader.exec, by rw [← newAddress]; exact h.copy.entry, h.release.2.2, ?_, ?_,
    read.field 288 24 (by decide), write.field 288 24 (by decide)⟩
  · rw [bottom h.copy.depth, BitVec.toNat_add]
    change ((low + 16).toNat + 16) % 2 ^ 64 % 16 = 8
    have align := h.copy.aligned
    have := h.copy.write.1
    omega
  rw [bottom h.copy.depth]
  exact ⟨h.copy.read.field 16 24 (by decide), h.copy.write.field 16 24 (by decide)⟩

/-- The allocator and its two spill slots avoid all linked images. -/
theorem Inputs.links (h : Inputs p live m r base sp low fs err canary data n)
    (reader : Reader p m base sp fs data n) :
    GetOp.Links (readerLive live low) (base + 0xd3b0) (sp - 96) m := by
  have safe {a : Word} {k : Nat} (ex : UserSpan p.executable a k) :
      DisjointRead (sp - 96 - 8) 24 a k := by
    rw [bottom h.copy.depth]
    exact (textAway h.copy.write ex).storeField 16 24 (by decide)
  refine ⟨⟨h.liveText h.reader reader.exec, safe reader.exec, reader.code⟩, ?_,
    ⟨h.liveText h.release.1 h.release.2.2, safe h.release.2.2, h.release.2.1⟩,
    by simpa using h.child.field 0 24 (by decide)⟩
  rw [← newAddress]
  exact ⟨h.liveText h.copy.alloc.span h.copy.entry, safe h.copy.entry, h.copy.alloc.mapped⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
