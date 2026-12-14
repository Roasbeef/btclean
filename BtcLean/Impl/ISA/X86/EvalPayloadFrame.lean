import BtcLean.Impl.ISA.X86.EvalPayloadInputs

/-!
  # Reader writes and retained fields of x86-64 EvalScript

  GetScriptOp writes the opcode and iterator at offsets 180 and
  184, and the three pointers of the data vector at offset 288.

  Checked claims:
  * The reader can write each output and protect the caller link.
  * Other live reads outside the nested frame keep their values.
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

/-- The allocator spills and its pushed link miss every live range
outside the later copy helper's scratch area. -/
theorem awaySlots (top : sp = low + 136) (apart : DisjointRead low 136 a k) :
    DisjointRead (sp - 96 - 8) 24 a k := by
  rw [bottom top, BitVec.add_assoc]
  exact apart.storeField 32 24 (by decide)

/-- All fields, caller saves and input bytes remain available when
the reader allocates a new buffer. -/
theorem Inputs.protected (h : Inputs p live m r base sp low fs err canary data n) :
    Output.Live (readerLive live low) (slots sp) 88 (sp - 96 - 8) 24
      (sp + 288#64) data n := by
  have sep := awaySlots h.copy.depth (above h.copy.depth)
  have slots' := h.child.field 8 88 (by decide)
  rw [show sp - 96 - 8 + word 8 = sp - 96 from BitVec.sub_add_cancel _ _] at slots'
  refine ⟨slots', h.parent.field 184 8 (by decide), h.parent.field 180 4 (by decide),
    h.parent.field 288 24 (by decide), readerSpan h.script.1 (h.script.2.1.storeField 16 16
      (by decide)), sep.field 184 8 (by decide), sep.field 180 4 (by decide),
    sep.field 288 24 (by decide), awaySlots h.copy.depth h.script.2.1, ?_⟩
  have eq : sp - 96 + 24 = sp - 96 - 8 + 32 := by
    rw [BitVec.sub_eq_add_neg (sp - 96) 8, BitVec.add_assoc]
    rfl
  simp only [slots, eq]
  simpa using DisjointRead.atOffsets (sp - 96 - 8)
    (dst := 0) (src := 32) (width := 24) (count := 64) (by decide)

/-- A live read outside scratch and all three outputs survives the
reader call, including its initial link push. -/
def Kept (live : Word → Prop) (low sp : Word) (m out : Memory) : Prop :=
  ∀ a k, Span live a k → DisjointRead low 136 a k → DisjointRead (sp + 184#64) 8 a k →
    DisjointRead (sp + 180#64) 4 a k → DisjointRead (sp + 288#64) 24 a k →
    readLE out a k = readLE m a k

/-- The reader's protected ranges give the interpreter's preservation
guarantee after removing the pushed return address. -/
theorem kept (top : sp = low + 136) (frame : Framed m heap (sp - 8) 8)
    (keep : Output.Retained (readerLive live low) (slots sp) 88 (sp - 96 - 8) 24
      (sp + 288#64) 0 0 heap out) : Kept live low sp m out := by
  intro a j span child it dst hdr
  refine (keep _ _ ⟨readerSpan span (child.storeField 16 16 (by decide)), awaySlots top child,
    ⟨Output.narrow (Numeric.childGap top child) (by decide), it, dst⟩, hdr,
    fun _ _ => Nat.zero_le _⟩).trans (frame _ _ ?_)
  rw [top, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact child.storeField 128 8 (by decide)

/-- The reader cannot overwrite live data outside both stack frames. -/
theorem Kept.external (h : Kept live low sp m out) (span : Span live a k)
    (child : DisjointRead low 136 a k) (parent : DisjointRead sp 1848 a k) :
    readLE out a k = readLE m a k :=
  h a k span child (parent.storeField 184 8 (by decide)) (parent.storeField 180 4 (by decide))
    (parent.storeField 288 24 (by decide))

/-- The reader's outputs and the initial vector header cannot overlap. -/
theorem vectorSpace {bytes : List UInt8}
    (reader : Reader p m base sp fs data bytes.length)
    (write : UserSpan p.writable sp 1848)
    (script : DisjointRead sp 1848 data bytes.length) :
    Output.Space (slots sp) 88 (sp + 288#64) 0 0 (base + 0xd3b0) coreAMD64GetOp data bytes := by
  refine ⟨by decide, ?_, by decide, ⟨Output.narrow ((belowReader sp).field 288 24 (by decide))
    (by decide), DisjointRead.atOffsets sp (by decide), DisjointRead.atOffsets sp (by decide)⟩,
    ⟨?_, ?_, ?_⟩, fun _ _ => Nat.zero_le _,
    (textAway write reader.exec).storeField 288 24 (by decide),
    script.storeField 288 24 (by decide), fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  · intro eq
    have h := congrArg BitVec.toNat eq
    have bound := write.1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h
    change (sp.toNat + 288) % 2 ^ 64 = 0 at h
    omega
  all_goals intro i hi; omega

/-- Executable code lies outside every reader write. -/
theorem codeOutside (reader : Reader p m base sp fs data n)
    (write : UserSpan p.writable sp 1848) (ex : UserSpan p.executable a k) :
    Output.Outside (slots sp) 88 (sp + 288#64) 0 0 a k := by
  have sep := textAway write ex
  exact ⟨⟨Output.narrow (textAway reader.write ex) (by decide), sep.storeField 184 8 (by decide),
    sep.storeField 180 4 (by decide)⟩, sep.storeField 288 24 (by decide),
    fun _ _ => Nat.zero_le _⟩

/-- The caller link falls above the two spills and the private saves.
The iterator, opcode and vector stores avoid it. -/
theorem Inputs.caller (h : Inputs p live m r base sp low fs err canary data n)
    (clear : (slots sp).Clear 88 (sp - 8) 8) :
    Output.Protected (readerLive live low) (slots sp) 88 (sp - 96 - 8) 24
      (sp + 288#64) 0 0 (sp - 8) 8 := by
  have loc : sp - 8 = sp - 96 - 8 + word 96 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨loc.symm ▸ h.child.field 96 8 (by decide), ?_, clear, ?_, fun _ _ => Nat.zero_le _⟩
  · rw [loc]
    simpa using DisjointRead.atOffsets (sp - 96 - 8)
      (dst := 0) (width := 24) (src := 96) (count := 8) (by decide)
  apply DisjointRead.flip
  have eq : sp - 8 = low + 128#64 := by
    rw [h.copy.depth, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [eq]
  exact ((above h.copy.depth).storeField 128 8 (by decide)).field 288 24 (by decide)

end BtcLean.Impl.ISA.X86.Eval.Payload
