import BtcLean.Impl.ISA.X86.EvalPayloadBoth

/-!
  # Live x86-64 text at the second push

  The second reader can take a checked path with no external calls,
  or allocate a larger vector and release the previous buffer. Both
  paths keep all executable bytes protected by the caller.

  Checked claims:
  * The reader preserves live text through its checked return.
  * The original images and the thread guard survive both reads.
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


variable {next : UInt8} {cursor old dest : Word} {cap : Nat}
  {loop invoke : State} {suffix : List UInt8}

/-- On either capacity branch the checked second read preserves
the live executable bytes, including across a sized delete. -/
theorem SecondPath.mapped {code : Array (BitVec 8)}
    (run : SecondPath p live response base sp low old cap dest n s t)
    (image : Mapped a code s.mem) (ex : UserSpan p.executable a code.size)
    (span : Span (readerLive live low) a code.size) : Mapped a code t.mem := by
  obtain ⟨before, route, _, step⟩ := run
  split at route
  · exact preserve (route.2.tail step) image ex
  obtain ⟨nonnull, _, _, mid, request, release⟩ := route
  rw [GetOp.ViaRelease, ite_eq_right nonnull] at release
  obtain ⟨_, _, first, _, _, _, _, _, _, _, _, resume, _, last⟩ := release
  have loaded := preserve first (request.mapped image ex span) ex
  exact preserve (last.tail step) (resume.2.2.2.2.mapped span loaded) ex

/-- The original images, data permissions and guard are still
available after the reader has processed the second token. -/
theorem ReadBack.restore
    (state : ReadBack p live base sp low fs err ret cursor stop dest fresh ptr
      cap r bytes suffix m t)
    (prog : Program p m base sp fs err canary ret r data stop (op :: tail))
    (env : Inputs p live m r base sp low fs err canary data (op :: tail).length)
    (first : Allocated p live response base sp low buf bytes.length ⟨base, r, f, m, fs⟩ s)
    (calls : Insertion p live response base fn low buf fresh ptr bytes.length s u)
    (trace : CheckedTrace p u loop) (path : CheckedTrace p loop invoke)
    (run : SecondPath p (withStack live fresh ptr bytes.length) response base sp low
      buf bytes.length dest (Output.payload suffix).length invoke t) :
    Inputs p live t.mem r base sp low fs err canary data (op :: tail).length ∧
    Mapped base coreAMD64EvalScript t.mem ∧ Mapped (base + 0xd3b0) coreAMD64GetOp t.mem := by
  unfold Allocated at first
  have mapped {a : Word} {code : Array (BitVec 8)}
      (text : Mapped a code m) (ex : UserSpan p.executable a code.size)
      (span : Span live a code.size) : Mapped a code t.mem := by
    have liveText := env.liveText span ex
    have copied := calls.mapped (first.mapped text ex liveText) ex span
    exact run.mapped (preserve (trace.trans path) copied ex) ex
      (liveText.mono fun _ h => ⟨.inl (.inl h.1), h.2⟩)
  have key := env.copy.key
  have frame := state.2.2.2.1
  have same := (frame.prior _ _ ⟨key.1, key.2.2.2⟩ prog.caller.2.1).trans
    (pending_read m prog.caller.2.2.1)
  refine ⟨?_, mapped prog.ready.text prog.ready.exec env.reserved.image,
    mapped prog.reader.code prog.reader.exec env.reader⟩
  simpa [word] using env.forNext mapped same
    (show 0 + (op :: tail).length ≤ (op :: tail).length by omega)

end BtcLean.Impl.ISA.X86.Eval.Payload
