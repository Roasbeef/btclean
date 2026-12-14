import BtcLean.Impl.ISA.X86.EvalPayloadFinish
import BtcLean.Impl.ISA.X86.EvalPayloadLibrary

/-!
  # From the x86-64 copy helper to the interpreter's return

  The first reader and copy use overlapping stack areas. Only the
  surviving fields of their shared caller are needed for cleanup.

  Checked claims:
  * The status, cursor, saved registers and guard survive insertion.
  * The final linked return restores the ABI and exposes the token bytes.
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

/-- A live interpreter slot lies above the copy helper's frame and
outside the destination object. -/
theorem Copied.slot (copy : Copied live low (r 7) m out)
    (res : LiveExit live base sp (r 7) err) (top : sp = low + 136)
    (off : Word) (j : Nat) (fits : off.toNat + j ≤ 1856) :
    readLE out (sp + off) j = readLE m (sp + off) j := by
  simpa using copy _ _ (res.frame.field off.toNat j fits)
    (((above top).storeField 16 112 (by decide)).field off.toNat j fits)
    (res.away.field off.toNat j fits)

/-- The reader and stack copy preserve both canary words and the
six saves and return slot at the top of the interpreter frame. -/
theorem savedAfter {mem : Memory}
    (env : Inputs p live m r base sp low fs err canary data k)
    (frame : ExitFrame p heap base sp fs ret err r)
    (kept : Kept live low sp heap mem) (copy : Copied live low (r 7) mem out) :
    Retained p out sp fs ret r := by
  have key := env.copy.key
  have slot := copy.slot env.reserved env.copy.depth
  have same := kept.slot env.reserved env.copy.depth
  have tls := copy _ _ key.1 (key.2.2.2.1.storeField 16 112 (by decide)) key.2.2.2.2
  refine frame.kept.after ?_
    (tls.trans (kept.external key.1 key.2.2.2.1 frame.safe))
    ((slot _ _ (by decide)).trans (same _ _ (by decide) (by decide) (by decide)))
  intro off lo hi
  exact (slot _ _ (by omega)).trans (same _ _ (by omega) (by omega) (by omega))

/-- A successful interpreter return with a one-element stack and
every byte outside the specified writes and frames preserved. -/
def Success (live : Word → Prop) (r : Nat → Word) (sp low fs err ret fresh ptr : Word)
    (bytes : List UInt8) (m : Memory) (t : State) : Prop :=
  t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 1 ∧
    Result live r sp low err fresh ptr bytes m t.mem

/-- The checked insertion returns to the interpreter. Its final
iteration releases the reader buffer and restores the caller with
the actual copied bytes still in the main stack. -/
theorem resume (env : Inputs p live m r base sp low fs err canary data k)
    (text : Mapped base coreAMD64EvalScript m)
    (endAt : data + word token.byteSize = stop)
    (first : Allocated p live response base sp low buf token.data.length ⟨base, r, f, m, fs⟩ s)
    (ready : Ready p live base sp low fs err canary ret data stop buf token r m s)
    (calls : Insertion p live response base fn low buf fresh ptr token.data.length s t)
    (alloc : StackMove.Allocation (withBuffer live buf token.data.length) p fresh)
    (storage : DataAllocation (withHeader (withBuffer live buf token.data.length) fresh)
      p ptr token.data.length)
    (filled : StackCopy.Filled (withBuffer live buf token.data.length) s.regs
      (low + 16) fs fresh ptr s.mem token.data t)
    (runtime : Releases p (retained live low fresh ptr token.data.length) response
      base sp buf token.data.length t) :
    ∃ back, ViaDelete p (retained live low fresh ptr token.data.length) response base sp
        buf token.data.length t back ∧
      Returns p back (Success live r sp low fs err ret fresh ptr token.data m) := by
  obtain ⟨_, _, rsp, link, bp, stack, dst, _, src, _, zero, active, last, cursor, _, reader,
    vec, _, prior, frame, exit, kept⟩ := ready
  obtain ⟨pc, regs, flags, after, seg⟩ := t
  obtain ⟨addr, tls, restored, header, item, preserve⟩ := filled
  dsimp only at addr tls restored header item preserve
  rw [rsp, link] at addr
  subst pc seg
  rw [dst] at header preserve
  have copy : Copied live low (r 7) s.mem after :=
    fun a n span => preserve a n (span.mono (fun _ h => .inl h))
  have slot := copy.slot env.reserved env.copy.depth
  have same (off : Word) (j : Nat) (fits : off.toNat + j ≤ 1856)
      (gap : off.toNat + j ≤ 180 ∨ 192 ≤ off.toNat)
      (noVec : off.toNat + j ≤ 288 ∨ 312 ≤ off.toNat) :
      readLE after (sp + off) j = readLE prior (sp + off) j :=
    (slot _ _ fits).trans (kept.slot env.reserved env.copy.depth off j fits gap noVec)
  have top : regs 4 = sp := by rw [restored.1, rsp, env.copy.depth, BitVec.add_assoc]; rfl
  have atEnd := ((slot 184#64 8 (by decide)).trans cursor).trans
    (endAt.trans ((slot 144#64 8 (by decide)).trans last).symm)
  have balanced := (congrArg (BitVec.truncate 32) (slot 96#64 4 (by decide))).trans zero
  have enabled := (congrArg (BitVec.truncate 32) (slot 112#64 4 (by decide))).trans active
  rw [src] at vec
  have cap := vec.1.2.2
  rw [BitVec.add_assoc] at cap
  unfold Allocated at first
  have image := calls.mapped
    (first.mapped text exit.exec (env.liveText env.reserved.image exit.exec))
    exit.exec env.reserved.image
  obtain ⟨span, mapped, ex⟩ := env.release
  have del := calls.mapped (first.mapped mapped ex (env.liveText span ex)) ex span
  obtain ⟨back, release, before, final, trace, dec, step, pc, key, abi, ok, stable⟩ :=
    finish (f := flags) env exit image del (savedAfter env exit kept copy) top
      (restored.2.2.1.trans bp) (restored.2.1.trans stack)
      ((same _ _ (by decide) (by decide) (by decide)).trans exit.slot)
      ((same _ _ (by decide) (by decide) (by decide)).trans exit.one)
      ((same _ _ (by decide) (by decide) (by decide)).trans exit.alt)
      ((same _ _ (by decide) (by decide) (by decide)).trans exit.last)
      enabled balanced atEnd header ((slot _ _ (by decide)).trans vec.1.1) reader.1.1
      ((slot 304#64 8 (by decide)).trans cap) runtime
  exact ⟨back, release, before, final, trace, dec, step, pc, key, abi, ok,
    resultAfter env frame kept copy header item reader alloc storage stable⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
