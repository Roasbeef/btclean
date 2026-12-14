import BtcLean.Impl.ISA.X86.EvalPayloadFollowing

/-!
  # The second x86-64 reader call after a nonempty push

  The length and pointer of the original script are read again.
  The new iterator points past the push and its complete prefix.

  Checked claims:
  * The original prevector and the unread bytes survive both calls.
  * The linked reader receives the suffix and prior vector capacity.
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


variable {next : UInt8} {cursor : Word}

private theorem field
    (frame : LoopFrame p live r m low sp fs err ret stop fresh ptr bytes out)
    (region : Numeric.Outside live low (r 7) a n)
    (safe : Numeric.SeparateData r sp err a n) (i j : Nat) (fits : i + j ≤ n) :
    readLE out (a + word i) j = readLE m (a + word i) j :=
  (frame.prior _ _ (region.field i j fits) (safe.1.field i j fits)).trans
    (pending_read m (safe.2.field i j fits))

/-- The original inline or external script object still computes
the same end, and the caller passes the unread suffix to the reader. -/
theorem LoopFrame.suffix
    (frame : LoopFrame p live r m low sp fs err ret stop fresh ptr bytes out)
    (prog : Program p m base sp fs err canary ret r data stop (op :: tail))
    (env : Inputs p live m r base sp low fs err canary data (op :: tail).length)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (parse : Script.Token.read op tail = some (token, next :: rest))
    (reader : Mapped (base + 0xd3b0) coreAMD64GetOp out) :
    EndAt out (r 6) stop ∧ ScriptRange out (data + word token.byteSize) stop (next :: rest) ∧
      Reader p out base sp fs (data + word token.byteSize) (next :: rest).length := by
  have view : ScriptRange out data stop (op :: tail) := by
    apply prog.view.after
    intro i hi
    have eq := field frame env.script prog.script i 1 (by omega)
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  have ptr : readLE out (r 6) 8 = readLE m (r 6) 8 := by
    simpa [word] using field frame object prog.object 0 8 (by decide)
  have storage : Storage out (r 6) data (op :: tail).length := by
    unfold Storage
    erw [ptr, field frame object prog.object 28 4 (by decide)]
    exact prog.storage
  obtain ⟨_, _, suffix, count⟩ := Script.Token.read_consumes parse
  have fits : token.byteSize + (next :: rest).length ≤ (op :: tail).length := by omega
  have h := prog.reader
  refine ⟨storage.endAt view, ?_, reader, h.exec, h.safe,
    ⟨h.script.1.field _ _ fits, h.script.2.1.field _ _ fits, h.script.2.2.field _ _ fits⟩,
    env.readable.field _ 1 (by simp only [List.length_cons] at *; omega), h.read, h.write, h.key⟩
  rw [suffix]
  exact view.drop (by omega)

/-- The reader executes at the linked address with the original end,
live vector, three references, complete suffix and pushed link. The
second call defaults to a full buffer. Later calls may reuse space. -/
def SecondCall (base sp fs cursor stop buf : Word) (cap : Nat) (suffix : List UInt8)
    (s t : State) (finish : Word := buf + word cap) : Prop :=
  ReaderCall base sp stop fs s.regs s.mem t ∧ GetOp.area t.regs = slots sp ∧
  (GetOp.area t.regs).Entry 88 (base + 0xd3b0) coreAMD64GetOp t.mem cursor (t.regs 6) suffix ∧
  readLE t.mem (t.regs 4) 8 = base + 533 ∧ (slots sp).Clear 88 (sp - 8) 8 ∧
  Output.Header t.mem (t.regs 1) buf finish (buf + word cap) ∧
  Framed s.mem t.mem (sp - 8) 8

/-- The checked call to GetScriptOp pushes a new link below the
interpreter frame and supplies its live vector and unconsumed bytes. -/
theorem Following.invoke
    (state : Following p live base sp low fs err ret cursor stop buf fresh ptr r bytes m s)
    (prog : Program p m base sp fs err canary ret r data stop (op :: tail))
    (image : Mapped base coreAMD64EvalScript s.mem)
    (endAt : EndAt s.mem (r 6) stop) (view : ScriptRange s.mem cursor stop (next :: rest))
    (reader : Reader p s.mem base sp fs cursor (next :: rest).length) :
    CheckedArrives p s
      (fun t => SecondCall base sp fs cursor stop buf bytes.length (next :: rest) s t) := by
  obtain ⟨pc, rs, fl, out, thread⟩ := s
  obtain ⟨site, tls, ⟨top, bp, obj⟩, frame, iter, vec⟩ := state
  dsimp only at site tls top bp obj frame iter vec image endAt view reader
  subst pc thread
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped image 0 2048
  have ex := region_span prog.ready.exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  obtain ⟨valid, regs, flags, trace, child, last, it, dst, src, saved, script, area,
      entry, link, clear, hdr, writes⟩ :=
    reader.enterWith (f := fl) code prog.access top bp frame.refs
      (by rw [obj]; exact endAt) (by rw [obj]; exact prog.size) (by rw [obj]; exact prog.ptr)
      ex view iter vec.1
  exact ⟨valid, _, trace, ⟨rfl, child, it, last, dst, src, rfl, rfl, saved.trans bp.symm, script⟩,
    area, entry, link, clear, hdr, writes⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
