import BtcLean.Impl.ISA.X86.EvalPayloadPosition

/-!
  # The x86-64 nonterminal data push

  The linked stack-depth test allows the one-element stack. A
  nonempty suffix takes the loop back edge with no cleanup call.

  Checked claims:
  * The cursor advances by the exact encoded length of the push.
  * Both copies of the token and the interpreter frame survive.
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


/-- On the second iteration the caller can read the same temporary
vector, while the main stack has its own copy of every byte. -/
def Following (p : Permissions) (live : Word → Prop)
    (base sp low fs err ret cursor stop buf fresh ptr : Word)
    (r : Nat → Word) (bytes : List UInt8) (m : Memory) (t : State) : Prop :=
  t.pc = base + 490 ∧ t.fsBase = fs ∧ Live sp (r 6) t.regs ∧
  LoopFrame p live r m low sp fs err ret stop fresh ptr bytes t.mem ∧
  readLE t.mem (sp + 184#64) 8 = cursor ∧
  Output.Holds t.mem (sp + 288#64) buf (buf + word bytes.length) bytes

/-- The linked return from insertion checks the stack depth and
enters the second iteration with position one and count zero. -/
theorem following (env : Inputs p live m r base sp low fs err canary data k)
    (text : Mapped base coreAMD64EvalScript m)
    (more : (data + word token.byteSize).toNat < stop.toNat)
    (first : Allocated p live response base sp low buf token.data.length ⟨base, r, f, m, fs⟩ s)
    (setup : Ready p live base sp low fs err canary ret data stop buf token r m s)
    (facts : SavedLoop r sp s.mem)
    (calls : Insertion p live response base fn low buf fresh ptr token.data.length s t)
    (alloc : StackMove.Allocation (withBuffer live buf token.data.length) p fresh)
    (storage : DataAllocation (withHeader (withBuffer live buf token.data.length) fresh)
      p ptr token.data.length)
    (filled : StackCopy.Filled (withBuffer live buf token.data.length) s.regs
      (low + 16) fs fresh ptr s.mem token.data t) :
    CheckedArrives p t (Following p live base sp low fs err ret (data + word token.byteSize)
      stop buf fresh ptr r token.data m) := by
  have ready := setup
  obtain ⟨_, _, rsp, link, bp, stack, dst, _, src, obj, _, active, last, cursor, _, reader,
      vec, _, prior, _, exit, kept⟩ := ready
  obtain ⟨pc, regs, flags, out, seg⟩ := t
  obtain ⟨addr, tls, restored, header, item, preserve⟩ := filled
  dsimp only at addr tls restored header item preserve
  rw [rsp, link] at addr
  subst pc seg
  rw [dst] at header preserve
  rw [src] at vec
  have copy : Copied live low (r 7) s.mem out :=
    fun a n span => preserve a n (span.mono (fun _ h => .inl h))
  have slot := copy.slot env.reserved env.copy.depth
  have initial := kept.slot env.reserved env.copy.depth
  have top : regs 4 = sp := by rw [restored.1, rsp, env.copy.depth, BitVec.add_assoc]; rfl
  have next := (slot 184#64 8 (by decide)).trans cursor
  have endAt := (slot 144#64 8 (by decide)).trans last
  have enabled := (congrArg (BitVec.truncate 32) (slot 112#64 4 (by decide))).trans active
  unfold Allocated at first
  have image := calls.mapped
    (first.mapped text exit.exec (env.liveText env.reserved.image exit.exec))
    exit.exec env.reserved.image
  obtain ⟨initialPC, ⟨pc, rs, fl, mem, thread⟩, path, dest, key, ⟨cur, fp, script⟩, same⟩ :=
    Eval.Copy.copiedAt (f := flags) (fs := fs) image exit.exec exit.access exit.write
      ((slot _ _ (by decide)).trans ((initial _ _ (by decide) (by decide) (by decide)).trans
        exit.alt))
      ((slot _ _ (by decide)).trans ((initial _ _ (by decide) (by decide) (by decide)).trans
        exit.last))
      top (restored.2.2.1.trans bp) (restored.2.1.trans stack) env.copy.output.2.1 header enabled
  dsimp only at dest key cur fp script same
  subst pc thread mem
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped image 0 2048
  have ex := region_span exit.exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  obtain ⟨_, u, step, pc, memory, tls, saved⟩ :=
    advance (f := fl) (fs := fs) code fp exit.access exit.write
      (exit.exec.2 8080 (by decide +kernel)).1 ex
  rw [next, endAt, ite_eq_left more] at pc
  refine ⟨initialPC, u, path.trans step, pc, tls, ⟨(saved 4 (by decide)).trans cur,
    (saved 5 (by decide)).trans fp, (saved 12 (by decide)).trans
      (script.trans (restored.2.2.2.1.trans obj))⟩, ?_⟩
  rw [memory]
  refine ⟨afterPosition env setup facts copy alloc storage header item, ?_,
    holdsAfter (copiedReader env reader vec preserve) reader
      (env.reserved.frame.field 108 4 (by decide)) (DisjointRead.atOffsets _ (by decide))⟩
  simp (disch := decide) only [increment, DisjointRead.read_field, next]

end BtcLean.Impl.ISA.X86.Eval.Payload
