import BtcLean.Impl.ISA.X86.EvalPayloadExisting

/-!
  # The release edge at the second x86-64 insertion

  The runtime handles a sized delete only after the second helper
  has relocated the original header. The reader and payloads stay live.

  Checked claims:
  * The checked release and return install the array at the caller.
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

open StackCopy (beforeMove afterMove ViaGrowth ViaRelease BeforeRelease Appended)

variable {array address : Word} {v w : State}

/-- The response function releases the first array only at a call
reached from the interpreter through both pushes and the relocation. -/
def Retire (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs err canary ret data stop : Word) (r : Nat → Word) (f : Flags)
    (m : Memory) (len : Nat) (token : Script.Token) (rest : List UInt8)
    (other : Script.Token) : Prop :=
  let base := bias + coreAMD64EvalScriptBase
  let cursor := data + word token.byteSize
  let cap := max token.data.length other.data.length
  ∀ buf fresh ptr dest t u,
    ReachedAppend p live response base fn sp low fs cursor stop buf fresh ptr dest
      token.data.length other.data.length rest ⟨base, r, f, m, fs⟩ t →
    CheckedTrace p t u → AppendCall base sp low fs (r 7) (r 6) (fresh + 24) t.mem u →
    AtAppend p live base sp low fs err canary ret data stop cursor dest fresh ptr
      len cap r token.data other m u →
    StackCopy.GrowRelease p (keeping live ptr dest token.data.length cap) response
      (bias + coreAMD64StackCopyBase) fn (low + 16) fresh dest 1 other.data.length u

/-- The second helper performs two allocations, the copy and
relocation, the old header release and the checked RET. -/
def ViaAppend (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn low fresh ptr dest array address : Word) (n k cap : Nat) (u w : State) : Prop :=
  ∃ v back before,
    ViaGrowth p (appending live fresh ptr dest n cap) response base fn (low + 16) dest
      array address 1 k u v ∧ v.pc = base + 333 ∧
    ViaRelease p (afterMove (keeping live ptr dest n cap) array address 1 k)
      response base (low + 16) fresh 1 v back ∧
    CheckedTrace p back before ∧ firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
    CheckedStep p before w

/-- After relocating the singleton, the checked helper calls sized
delete with the old 24-byte array and returns the new two-item stack. -/
theorem AtAppend.retire
    (state : AtAppend p live (bias + coreAMD64EvalScriptBase) sp low fs err canary ret
      data stop cursor dest fresh ptr k cap r bytes token m u)
    (call : AppendCall (bias + coreAMD64EvalScriptBase) sp low fs (r 7) (r 6) (fresh + 24) heap u)
    (exec : UserSpan p.executable (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size)
    (access : UserSpan p.readable sp 1848)
    (alloc : StackMove.Allocation (withBuffer live old bytes.length) p fresh)
    (storage : DataAllocation (withHeader (withBuffer live old bytes.length) fresh)
      p ptr bytes.length)
    (path : ViaGrowth p (appending live fresh ptr dest bytes.length cap) response
      (bias + coreAMD64StackCopyBase) fn (low + 16) dest array address 1 token.data.length u v)
    (grown : DataAllocation (appending live fresh ptr dest bytes.length cap) p array 48)
    (payload : DataAllocation (withBuffer (appending live fresh ptr dest bytes.length cap)
      array 48) p address token.data.length)
    (ready : BeforeRelease (appending live fresh ptr dest bytes.length cap)
      (bias + coreAMD64StackCopyBase) (low + 16) fs canary fresh array address 1 u.regs u.mem
      token.data v)
    (release : StackCopy.GrowRelease p (keeping live ptr dest bytes.length cap) response
      (bias + coreAMD64StackCopyBase) fn (low + 16) fresh dest 1 token.data.length u) :
    ∃ w, ViaAppend p live response (bias + coreAMD64StackCopyBase) fn low fresh ptr dest
        array address bytes.length token.data.length cap u w ∧
      Appended (keeping live ptr dest bytes.length cap) u.regs (low + 16) fs fresh array
        address 1 u.mem token.data w := by
  have env := state.inputs call exec access alloc storage
  have via := path
  rw [appending_eq] at via grown payload ready
  have free := (StackCopy.releaseSpans env.array grown payload).2.2
  obtain ⟨back, deleted, before, final, trace, ret, step, post⟩ :=
    StackCopy.returns_relocated env grown payload ready
      (release _ _ _ via ready.1 grown payload free)
  exact ⟨final, ⟨v, back, before, path, ready.1, deleted, trace, ret, step⟩, post⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
