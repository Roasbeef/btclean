import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceFrame

/-!
  # The unread suffix of a sequence of RV64 pushes

  Checked claims:
  * Each token advances the original readable range by its full width.
  * Every protected read sees the represented suffix and script end.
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

/-- The remaining bytes in the original script stay clear of each
caller's stack writes, including the cursor and reader fields. -/
structure Source (p : Permissions) (live : Word → Prop) (sp stop : Word)
    (r : Nat → Word) (m : Memory) (cursor : Word) (suffix : List UInt8) : Prop where
  /-- The range ends at the original script end. -/
  view : ScriptRange m cursor stop suffix
  /-- All remaining bytes are live. -/
  span : Span live cursor suffix.length
  /-- All remaining bytes are readable. -/
  read : Span p.readable cursor suffix.length
  /-- The reader and insertion spill slots avoid the suffix. -/
  low : DisjointRead (sp + -112) 112 cursor suffix.length
  /-- The interpreter frame and initialization stores avoid the suffix. -/
  safe : Numeric.SeparateData r sp cursor suffix.length
  /-- Publication of the stack does not affect any unread bytes. -/
  away : DisjointRead (r 10) 24 cursor suffix.length

/-- The initial range is the full represented script. -/
theorem Setup.source (setup : Setup p live m r bias fn sp guard canary data stop program) :
    Source p live sp stop r m data program :=
  ⟨setup.prog.view, setup.env.script, setup.readable, setup.prog.reader.script.1,
    setup.prog.script, setup.away⟩

/-- Consuming the encoding and its data leaves the exact next range. -/
theorem Source.drop (h : Source p live sp stop r m cursor (op :: tail))
    (parse : Script.Token.read op tail = some (token, rest)) :
    Source p live sp stop r m (cursor + word token.byteSize) rest := by
  obtain ⟨_, _, suffix, count⟩ := Script.Token.read_consumes parse
  have fits : token.byteSize + rest.length ≤ (op :: tail).length := by omega
  exact ⟨suffix.symm ▸ h.view.drop (by omega), h.span.field _ _ fits, h.read.field _ _ fits,
    h.low.field _ _ fits, ⟨h.safe.1.field _ _ fits, h.safe.2.field _ _ fits⟩, h.away.field _ _ fits⟩

/-- All live suffix bytes are present in the current heap. -/
theorem Source.after (h : Source p live sp stop r m cursor suffix)
    (keep : CopiedReads live r sp m heap) : ScriptRange heap cursor stop suffix := by
  apply h.view.after
  intro i hi
  have eq := keep.field h.span h.low h.safe h.away i 1 (by omega)
  rw [readByte, readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The current script object still computes the original end pointer. -/
theorem Setup.endAt (setup : Setup p live m r bias fn sp guard canary data stop program)
    (keep : CopiedReads live r sp m heap) : EndAt heap (r 11) stop := by
  have same := keep.field setup.object setup.low setup.prog.object setup.stack
  have ptr : readLE heap (r 11) 8 = readLE m (r 11) 8 := by
    simpa [word] using same 0 8 (by decide)
  have storage : Storage heap (r 11) data program.length := by
    unfold Storage
    erw [ptr, same 28 4 (by decide)]
    exact setup.prog.storage
  exact storage.endAt (setup.source.after keep)

/-- Each originally live executable image is still available. -/
def Images (p : Permissions) (live : Word → Prop) (m out : Memory) : Prop :=
  ∀ {a : Word} {code : Array (BitVec 8)}, Text.Mapped a code m →
    TextAccess p a code.size → Span live a code.size → Text.Mapped a code out

/-- The checked reader call sees the actual end pointer and obtains
the references to the reader vector and cursor from the frame. -/
theorem Setup.readerCall
    (setup : Setup p live m r bias fn sp guard canary data stop program)
    (stable : Stable p live (bias + coreRV64EvalScriptBase) sp guard canary r m heap)
    (images : Images p live m heap)
    (active : Registers r sp stop n regs) :
    let base := bias + coreRV64EvalScriptBase
    ∃ call, CheckedTrace p ⟨base + 372, regs, heap⟩ call ∧ ReaderCall base regs heap call := by
  have prog := setup.prog
  have image := images prog.ready.text prog.ready.exec setup.copy.reserved.image
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have prefixMap := region_mapped image 0 1408
  have fetch := region_span prog.ready.exec.2 fits
  rw [BitVec.add_zero] at prefixMap fetch
  have top := active.1.1
  have obj := active.1.2.2.2.2.1
  have endReg := active.2.2.2.2
  exact callReader prefixMap (top.symm ▸ prog.access) (top.symm ▸ prog.aligned)
    (top.symm ▸ stable.refs) (by rw [obj, endReg]; exact setup.endAt stable.prior)
    (obj.symm ▸ prog.size) (obj.symm ▸ prog.ptr) ⟨prog.ready.exec.1, fetch⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
