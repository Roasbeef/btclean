import BtcLean.Impl.ISA.X86.EvalDupGrowth

/-!
  # The occupied slots after x86-64 OP_DUP growth

  The helper relocates every original header without moving the
  inherited data. The last slot owns a new copy. Caller
  observations exclude the helper scratch, the temporary header
  and the updated main stack.

  Checked claims:
  * All old headers survive relocation.
  * With one inherited item the first and second slots both hold the inherited bytes.
  * The checked RET leaves the temporary header intact and
    reaches the release site with the original frame registers.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {count : Nat} {p : Permissions} {m heap out : Memory} {r regs : Nat → Word} {f : Flags}
  {base bias fn sp low fs err ret data stop canary old ptr buf array fresh : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8} {n : Nat}

variable {stack script a : Word} {k : Nat} {start mid moved back : State}

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open StackCopy (DataAllocation beforeMove)
open Payload (above textAway linkAt)
open Payload.Sequence (spareKept keepSpan)

open Payload (SpareKept spareLink bufferLive)

open Payload (withBuffer FullCalls)
open StackCopy (bothArrays afterMove)

/-- Live data outside the helper, temporary and main header
retains its original content. -/
def Effects (live : Word → Prop) (low sp stack : Word) (m out : Memory) : Prop :=
  ∀ a k, Span live a k → DisjointRead (low + 16) 120 a k →
    DisjointRead (sp + 736#64) 24 a k → DisjointRead stack 24 a k →
    readLE out a k = readLE m a k

/-- Every byte in an unaffected range still has its input value. -/
theorem Effects.byte {i : Nat} (h : Effects live low sp stack m out)
    (span : Span live a k) (free : DisjointRead (low + 16) 120 a k)
    (frame : DisjointRead (sp + 736#64) 24 a k) (obj : DisjointRead stack 24 a k)
    (hi : i < k) : out (a + word i) = m (a + word i) := by
  have same := h _ _ (span.field i 1 (by omega)) (free.field i 1 (by omega))
    (frame.field i 1 (by omega)) (obj.field i 1 (by omega))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- All live executable images remain mapped through the helper. -/
theorem Source.imageAfter
    (env : Source p live m bias sp low fs canary stack old buf bytes count)
    (kept : Effects live low sp stack m out) {code : Array (BitVec 8)}
    (mapped : Mapped a code m) (ex : UserSpan p.executable a code.size)
    (span : Span live a code.size) : Mapped a code out :=
  fun i hi => (kept.byte span (textAway env.caller.write ex)
    ((textAway env.frame.2.1 ex).storeField 736 24 (by decide))
    (textAway env.caller.output.2.2.1 ex) hi).trans (mapped i hi)

/-- The original and duplicate occupy a full two-item stack. -/
def Pair (stack array buf fresh : Word) (bytes : List UInt8) (out : Memory) : Prop :=
  Output.Header out stack array (array + 48) (array + 48) ∧
    Output.Holds out array buf (buf + word bytes.length) bytes ∧
    Output.Holds out (array + 24) fresh (fresh + word bytes.length) bytes

/-- The linked return updates the main vector, transports all old
headers to the new allocation and appends a copy of the payload. -/
def Placed (stack old array fresh : Word) (count : Nat) (bytes : List UInt8)
    (m out : Memory) : Prop :=
  Output.Header out stack array (array + word (24 * (count + 1)))
    (array + word (48 * count)) ∧
    StackItems.Headers m out old array count ∧
    Output.Holds out (array + word (24 * count)) fresh (fresh + word bytes.length) bytes

/-- Before relocation the entire old allocation lies outside the
private scratch, link and temporary vector. -/
theorem Source.prior (env : Source p live m bias sp low fs canary stack old buf bytes count)
    (kept : Before live sp old m out count) : StackItems.Headers m out old old count := by
  have span : Span (protectedAt live sp old count) old (24 * count) :=
    bufferLive (StackItems.restrictFresh env.storage (fun _ h => h.1))
  have link := linkGap env.caller.depth (env.storage.apart env.caller.frame).flip
  have gap := (env.storage.apart env.frame.2.2.1).flip.storeField 736 24 (by decide)
  exact StackItems.headersOfReads fun i k hi => kept _ _ (span.field i k hi)
    (link.field i k hi) (gap.field i k hi)

/-- From any legal full input the checked helper returns with every
old header relocated and the temporary still ready for release. -/
theorem relocated (env : Source p live m bias sp low fs canary stack old buf bytes count)
    (call : AtGrowth bias sp fs stack script (lastSlot old count) t)
    (kept : Before live sp old m t.mem count)
    (payload : Output.Holds t.mem (sp + 736#64) ptr (ptr + word bytes.length) bytes)
    (post : StackCopy.Appended (withBuffer live ptr bytes.length) t.regs (low + 16)
      fs old array fresh count t.mem bytes u) :
    u.pc = site bias + 219 ∧ u.fsBase = fs ∧ Live sp script u.regs ∧
      Effects live low sp stack m u.mem ∧ Placed stack old array fresh count bytes m u.mem ∧
      Output.Header u.mem (sp + 736#64) ptr (ptr + word bytes.length)
        (ptr + word bytes.length) := by
  obtain ⟨_, _, top, fp, obj, dst, _, _, link⟩ := call
  obtain ⟨addr, tls, restored, head, item, prior, keep⟩ := post
  rw [top, link] at addr
  rw [dst] at head keep
  have stayed : Effects live low sp stack m u.mem := by
    intro a k span scratch frame slot
    exact (keep _ _ (span.mono fun _ h => .inl h) (Output.narrow scratch (by decide)) slot).trans
      (env.stable kept span scratch frame)
  have rsp := restored.1
  rw [top, BitVec.sub_add_cancel] at rsp
  refine ⟨addr, tls, ⟨rsp, restored.2.2.1.trans fp, restored.2.2.2.1.trans obj⟩, stayed,
    ⟨head, ?_, item⟩, payload.1.after ?_⟩
  · intro i hi a b c header
    exact prior i hi a b c (env.prior kept i hi a b c header)
  intro i hi
  exact keep _ _ ((env.temporary.1.mono fun _ h => .inl h).field i 8 hi)
    ((((above env.caller.depth).storeField 16 112 (by decide)).field 736 24 (by decide)).field
      i 8 hi) ((env.frame.2.2.2.1.field 736 24 (by decide)).field i 8 hi)

/-- The helper's return restores the interpreter, keeps the temporary
and produces both exact payloads in their respective slots. -/
theorem grown (env : Source p live m bias sp low fs canary stack old buf bytes)
    (away : DisjointRead stack 24 buf bytes.length)
    (call : AtGrowth bias sp fs stack script old t)
    (kept : Before live sp old m t.mem)
    (payload : Output.Holds t.mem (sp + 736#64) ptr (ptr + word bytes.length) bytes)
    (post : StackCopy.Appended (withBuffer live ptr bytes.length) t.regs (low + 16)
      fs old array fresh 1 t.mem bytes u) :
    u.pc = site bias + 219 ∧ u.fsBase = fs ∧ Live sp script u.regs ∧
      Effects live low sp stack m u.mem ∧ Pair stack array buf fresh bytes u.mem ∧
      Output.Header u.mem (sp + 736#64) ptr (ptr + word bytes.length)
        (ptr + word bytes.length) := by
  obtain ⟨pc, tls, regs, stayed, ⟨head, prior, item⟩, temp⟩ := relocated env call kept payload post
  have first := prior 0 (by decide)
  rw [show word (24 * 0) = 0#64 by rfl, BitVec.add_zero, BitVec.add_zero] at first
  refine ⟨pc, tls, regs, stayed, ⟨head, ⟨first _ _ _ env.item.1, ?_⟩, item⟩, temp⟩
  intro i hi
  exact (stayed.byte env.payload.2.1 env.payload.2.2.1 env.temporary.2.2 away hi).trans
    (env.item.2 i hi)

end BtcLean.Impl.ISA.X86.Eval.Dup
