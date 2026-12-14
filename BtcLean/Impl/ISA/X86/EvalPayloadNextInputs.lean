import BtcLean.Impl.ISA.X86.EvalPayloadReadBack

/-!
  # Second reader resources in the x86-64 interpreter

  The original script and heap bindings survive the first two calls.
  The nested guard and the caller's link are separate from old data.

  Checked claims:
  * The live set extends to both allocations of the copied item.
  * The reader may replace any byte in its own buffer.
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

variable {ptr bias fn fresh : Word} {bytes : List UInt8}

open StackCopy (DataAllocation withHeader)
open Numeric (pushLink pushLink_read)


variable {next : UInt8} {cursor old : Word} {cap : Nat}
  {loop call : State} {suffix : List UInt8}

/-- Preserve the original runtime code and TLS value across insertion,
then restrict the readable input to the remaining suffix. -/
theorem Inputs.forNext
    (env : Inputs p live m r base sp low fs err canary data n)
    (mapped : ∀ {a : Word} {code : Array (BitVec 8)},
      Mapped a code m → UserSpan p.executable a code.size → Span live a code.size →
        Mapped a code out)
    (key : readLE out (fs + 40) 8 = readLE m (fs + 40) 8)
    {offset : Nat} (fits : offset + k ≤ n) :
    Inputs p live out r base sp low fs err canary (data + word offset) k := by
  have h := env.copy
  obtain ⟨span, image, ex⟩ := env.release
  exact ⟨env.reserved, { h with
      code := ⟨h.code.span, h.code.apart, mapped h.code.mapped h.exec h.code.span⟩
      alloc := ⟨h.alloc.span, h.alloc.apart, mapped h.alloc.mapped h.entry h.alloc.span⟩
      key := ⟨h.key.1, h.key.2.1, key.trans h.key.2.2.1, h.key.2.2.2⟩ },
    env.script.field _ _ fits, env.readable.field _ _ fits, env.reader,
    ⟨span, mapped image ex span, ex⟩⟩

/-- A larger live set protects all of the original input and caller. -/
theorem Inputs.extend {more : Word → Prop}
    (env : Inputs p live m r base sp low fs err canary data n)
    (sub : ∀ x, live x → more x) :
    Inputs p more m r base sp low fs err canary data n := by
  have res := env.reserved
  have h := env.copy
  refine ⟨⟨res.image.mono sub, res.frame.mono sub, res.away, fun nz =>
      ⟨(res.status nz).1.mono sub, (res.status nz).2⟩⟩, { h with
      frame := h.frame.mono sub
      code := ⟨h.code.span.mono sub, h.code.apart, h.code.mapped⟩
      alloc := ⟨h.alloc.span.mono sub, h.alloc.apart, h.alloc.mapped⟩
      key := ⟨h.key.1.mono sub, h.key.2⟩
      output := ⟨h.output.1.mono sub, h.output.2⟩ },
    ⟨env.script.1.mono sub, env.script.2⟩, env.readable, env.reader.mono sub,
    ⟨env.release.1.mono sub, env.release.2⟩⟩

/-- The current reader buffer misses the callee frame, both references,
the vector header, the linked text and all remaining script bytes. -/
theorem Inputs.space
    (env : Inputs p live m r base sp low fs err canary data suffix.length)
    (reader : Reader p m base sp fs data suffix.length)
    (write : UserSpan p.writable sp 1848)
    (script : DisjointRead sp 1848 data suffix.length)
    (bufFresh : DataAllocation live p buf cap) :
    Output.Space (slots sp) 88 (sp + 288#64) buf cap (base + 0xd3b0) coreAMD64GetOp
      data suffix := by
  have empty := vectorSpace (bytes := suffix) reader write script
  have safe := env.protected
  have gap {a : Word} {j : Nat} (span : Span (readerLive live low) a j) :
      DisjointRead buf cap a j := bufFresh.apart (span.mono fun _ h => h.1)
  have bound := bufFresh.2.2.2.1
  exact ⟨empty.room, empty.nonnull, by omega, empty.header,
    ⟨(gap safe.stack).flip, (gap safe.cursor).flip, (gap safe.opcode).flip⟩,
    gap safe.header, empty.headerCode, empty.headerScript,
    bufFresh.apart env.reader, bufFresh.apart env.script.1⟩

/-- An executable symbol remains outside the vector writes even when
the caller has already allocated a nonempty buffer. -/
theorem bufferOutside
    (reader : Reader p m base sp fs data n) (write : UserSpan p.writable sp 1848)
    (ex : UserSpan p.executable a k) (bufFresh : DataAllocation live p buf cap) :
    Output.Outside (slots sp) 88 (sp + 288#64) buf cap a k := by
  have old := codeOutside reader write ex
  exact ⟨old.1, old.2.1, textAway bufFresh.2.1 ex⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
