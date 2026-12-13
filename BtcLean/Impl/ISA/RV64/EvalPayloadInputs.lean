import BtcLean.Impl.ISA.RV64.EvalReaderVector
import BtcLean.Impl.ISA.RV64.EvalReadReturn
import BtcLean.Impl.ISA.RV64.GetOpCheckedResult

/-!
  # The first payload allocation in the RV64 interpreter

  EvalScript reserves a data vector in its own frame. GetScriptOp
  starts with no buffer. Its two spill slots occupy the lowest
  sixteen bytes of its frame, below every interpreter field.

  Checked claims:
  * The reader may reuse those slots while protecting the caller's
    fields, input bytes and saved registers.
  * Both heap entry points avoid every reader write.
  * The reader, operator new and sized delete retain their linked
    bytes along any checked prefix.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open GetOp (newPC deletePC)

set_option maxRecDepth 65536

/-- The interpreter protects its frame, the reader, both linked heap
functions, the script and the guard across the payload allocation. -/
structure Inputs (p : Permissions) (live : Word → Prop) (m : Memory)
    (base sp guard data : Word) (n : Nat) : Prop where
  /-- The caller protects its entire frame. -/
  caller : Span live sp 1744
  /-- The allocator preserves all reader saves and spills. -/
  child : Span live (sp + -112) 112
  /-- The reader can make an aligned call. -/
  aligned : (sp + -112).toNat % 16 = 0
  /-- The script remains live through the call. -/
  script : Span live data n
  /-- The guard remains live through the call. -/
  key : Span live guard 8
  /-- The allocator preserves the reader's text. -/
  reader : Span live (base + 0xa50a) coreRV64GetOp.size
  /-- The linked allocation entry is live, mapped and executable. -/
  alloc : Span live (newPC (base + 0xa50a)) coreRV64OperatorNew.size ∧
    Text.Mapped (newPC (base + 0xa50a)) coreRV64OperatorNew m ∧
    TextAccess p (newPC (base + 0xa50a)) coreRV64OperatorNew.size
  /-- The linked deletion entry is live, mapped and executable. -/
  release : Span live (deletePC (base + 0xa50a)) coreRV64SizedDelete.size ∧
    Text.Mapped (deletePC (base + 0xa50a)) coreRV64SizedDelete m ∧
    TextAccess p (deletePC (base + 0xa50a)) coreRV64SizedDelete.size

variable {p : Permissions} {live : Word → Prop} {m : Memory}
  {base sp guard data a : Word} {n k : Nat} {s t : State}

/-- All caller fields, source bytes and reader saves avoid the
sixteen bytes that the reader uses for spill slots. -/
theorem Inputs.protected (h : Inputs p live m base sp guard data n)
    (reader : Reader p m base sp guard data n) :
    Output.Live live (slots sp) 112 (sp + -112) 16 (sp + 312) data n := by
  have below := (belowReader sp).storeField 0 16 (by decide)
  rw [show (sp + -112) + word 0 = sp + -112 from BitVec.add_zero _] at below
  refine ⟨h.child, h.caller.field 208 8 (by decide), h.caller.field 204 4 (by decide),
    h.caller.field 312 24 (by decide), h.script, below.field 208 8 (by decide),
    below.field 204 4 (by decide), below.field 312 24 (by decide), ?_, ?_⟩
  · exact fun i hi => le_trans (by decide : 16 ≤ 112) (reader.script.1 i hi)
  · simpa [slots] using DisjointRead.atOffsets (sp + -112) (dst := 0) (width := 16)
      (src := 24) (count := 88) (by decide)

/-- Any executable range misses the reader frame, both references
and the interpreter's work vector. -/
theorem codeOutside (reader : Reader p m base sp guard data n)
    (write : Span p.writable sp 1744) (ex : Span p.executable a k) :
    Output.Outside (slots sp) 112 (sp + 312) 0 0 a k := by
  have gap := writableApart write ex
  exact ⟨⟨writableApart reader.write ex, gap.storeField 208 8 (by decide),
    gap.storeField 204 4 (by decide)⟩, gap.storeField 312 24 (by decide),
    fun _ _ => Nat.zero_le _⟩

/-- The reader call can resolve its own text and both heap entries
without overlapping the two spill slots. -/
theorem Inputs.links (h : Inputs p live m base sp guard data n)
    (reader : Reader p m base sp guard data n) :
    GetOp.Links live (base + 0xa50a) (sp + -112) m := by
  have gap {a : Word} {j : Nat} (ex : Span p.executable a j) :
      DisjointRead (sp + -112) 16 a j :=
    fun i hi => le_trans (by decide : 16 ≤ 112) (writableApart reader.write ex i hi)
  exact ⟨⟨h.reader, gap reader.exec.2, reader.code⟩,
    ⟨h.alloc.1, gap h.alloc.2.2.2, h.alloc.2.1⟩,
    ⟨h.release.1, gap h.release.2.2.2, h.release.2.1⟩,
    by simpa using h.child.field 0 16 (by decide),
    by simpa using Guard.aligned_add reader.exec.1 (off := 0) (by decide)⟩

/-- A checked path preserves the mapped heap functions and every
other input needed for the first allocation. -/
theorem Inputs.after (h : Inputs p live s.mem base sp guard data n)
    (path : CheckedTrace p s t) : Inputs p live t.mem base sp guard data n :=
  { h with
    alloc := ⟨h.alloc.1, path.mapped h.alloc.2.1 h.alloc.2.2.2, h.alloc.2.2⟩
    release := ⟨h.release.1, path.mapped h.release.2.1 h.release.2.2.2, h.release.2.2⟩ }

end BtcLean.Impl.ISA.RV64.Eval.Payload
