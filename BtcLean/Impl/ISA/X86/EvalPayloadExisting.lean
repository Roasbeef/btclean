import BtcLean.Impl.ISA.X86.EvalPayloadInstalled

/-!
  # The old singleton array at the x86-64 release

  The temporary reader buffer and the first payload remain live.
  After relocation the first header alone may be returned to the heap.

  Checked claims:
  * The first header is disjoint from the remaining live bytes.
  * The second call supplies all inputs for the release and return.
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

open StackCopy (GrowthInputs beforeMove)

/-- These bytes survive the release of the first array. -/
def keeping (live : Word → Prop) (ptr dest : Word) (n cap : Nat) :=
  withBuffer (withBuffer live ptr n) dest cap

/-- Both descriptions of the live set at the second insertion
protect precisely the same bytes. -/
theorem appending_eq :
    appending live fresh ptr dest n cap = beforeMove (keeping live ptr dest n cap) fresh 1 := by
  funext x
  apply propext
  unfold appending beforeMove keeping withStack withBuffer withHeader
  tauto

/-- The old header does not alias the first payload, the current
reader allocation or the caller. This includes the case when the
reader has grown and released its initial buffer. -/
theorem oldHeader
    (alloc : StackMove.Allocation (withBuffer live old n) p fresh)
    (storage : DataAllocation (withHeader (withBuffer live old n) fresh) p ptr n)
    (buffer : DataAllocation (withStack live fresh ptr n) p dest cap) :
    DataAllocation (keeping live ptr dest n cap) p fresh 24 := by
  have elem : StackMove.Allocation live p fresh := freshPrior alloc fun _ h => .inl h
  have span : Span (withStack live fresh ptr n) fresh 24 :=
    (StackCopy.elementLive elem).mono (fun _ h => .inl h)
  refine ⟨⟨elem.1.1, elem.1.2.1, elem.1.2.2.1, ?_⟩, elem.2⟩
  intro i hi h
  rcases h with (prev | byte) | temp
  · exact elem.1.2.2.2 i hi prev
  · exact (Nat.not_lt_of_ge (storage.apart (StackCopy.elementLive alloc) i hi)) byte
  · exact (Nat.not_lt_of_ge (buffer.apart span i hi)) temp

/-- The helper enters with the right iterator, header, link,
reader and sized delete image at the same load bias. -/
theorem AtAppend.inputs
    (state : AtAppend p live (bias + coreAMD64EvalScriptBase) sp low fs err canary ret
      data stop cursor dest fresh ptr k cap r bytes token m u)
    (call : AppendCall (bias + coreAMD64EvalScriptBase) sp low fs (r 7) (r 6) (fresh + 24) heap u)
    (exec : UserSpan p.executable (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size)
    (access : UserSpan p.readable sp 1848)
    (alloc : StackMove.Allocation (withBuffer live old bytes.length) p fresh)
    (storage : DataAllocation (withHeader (withBuffer live old bytes.length) fresh)
      p ptr bytes.length) :
    GrowthInputs p (keeping live ptr dest bytes.length cap) u.mem u.regs bias low fs canary
      fresh 1 := by
  obtain ⟨env, _, _, _, link, _, header, buffer, _⟩ := state
  obtain ⟨_, _, top, _, _, dst, last, src, _⟩ := call
  have h : Inputs p (keeping live ptr dest bytes.length cap) u.mem r
      (bias + coreAMD64EvalScriptBase) sp low fs err canary data k :=
    env.extend (fun _ v => .inl (.inl v))
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, last⟩, oldHeader alloc storage buffer, by decide⟩
  · rw [top, dst, show low + 128#64 + 8 = sp by rw [env.copy.depth, BitVec.add_assoc]; rfl]
    exact h.copy
  · rw [link, BitVec.add_assoc _ 1094 1017]
    exact (exec.2 2111 (by decide +kernel)).1
  · rw [show bias + coreAMD64SizedDeleteBase =
        deletePC (bias + coreAMD64EvalScriptBase + 0xd3b0) by
      simp only [deletePC, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact h.release
  · rw [src, dst]
    exact ⟨h.reserved.frame.field 288 24 (by decide), Spend.xSlot access (by decide),
      ((above h.copy.depth).storeField 16 112 (by decide)).field 288 24 (by decide),
      h.reserved.away.field 288 24 (by decide)⟩
  rw [last] at header
  exact header

end BtcLean.Impl.ISA.X86.Eval.Payload
