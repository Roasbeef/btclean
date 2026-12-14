import BtcLean.Impl.ISA.X86.StackCopyGrowth

/-!
  # The second x86-64 insertion grows the stack

  At the copy-helper call, the first item and the temporary buffer
  are separate live allocations. The new array must avoid all of
  them, including any spare capacity in the reader.

  Checked claims:
  * The second insertion obtains a two-slot array and copies both headers.
  * Both payloads and the interpreter frame survive to the release site.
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

open StackCopy (GrowthRuntime BeforeRelease ViaGrowth)

/-- Up to the old-array release the first item and its storage
stay live together with the current reader allocation. -/
def appending (live : Word → Prop) (fresh ptr buf : Word) (n cap : Nat) : Word → Prop :=
  withBuffer (withStack live fresh ptr n) buf cap

/-- The checked second insertion reaches the end of relocation after
the allocation responses and, for multiple bytes, a memmove response. -/
theorem AtAppend.grow
    (state : AtAppend p live (bias + coreAMD64EvalScriptBase) sp low fs err canary ret
      data stop cursor dest fresh ptr k cap r bytes token m u)
    (call : AppendCall (bias + coreAMD64EvalScriptBase) sp low fs (r 7) (r 6) (fresh + 24) heap u)
    (access : UserSpan p.readable sp 1848)
    (safe : DisjointRead sp 1848 (fs + 40) 8)
    (reader : DataAllocation live p old bytes.length)
    (alloc : StackMove.Allocation (withBuffer live old bytes.length) p fresh)
    (storage : DataAllocation (withHeader (withBuffer live old bytes.length) fresh)
      p ptr bytes.length)
    (fits : token.data.length ≤ cap) (pos : 0 < token.data.length)
    (size : token.data.length ≤ 520)
    (runtime : GrowthRuntime p (appending live fresh ptr dest bytes.length cap)
      response bias fn (low + 16) 1 token.data.length u) :
    let extra := appending live fresh ptr dest bytes.length cap
    let base := bias + coreAMD64StackCopyBase
    ∃ array address v,
      ViaGrowth p extra response base fn (low + 16) dest array address 1 token.data.length u v ∧
      DataAllocation extra p array 48 ∧
      DataAllocation (withBuffer extra array 48) p address token.data.length ∧
      BeforeRelease extra base (low + 16) fs canary fresh array address 1 u.regs u.mem
        token.data v := by
  obtain ⟨s, path, req, _⟩ := state.request call safe reader alloc storage fits
  obtain ⟨_, liveOld, _⟩ := liveStack reader alloc storage
  obtain ⟨pc, regs, flags, mem, thread⟩ := u
  obtain ⟨site, tls, _, _, _, _, _, src, _⟩ := call
  obtain ⟨env, _, _, _, _, _, _, buffer, vec⟩ := state
  dsimp only at site tls src env vec req
  subst pc thread
  let extra := appending live fresh ptr dest bytes.length cap
  have pre : Inputs p extra mem r (bias + coreAMD64EvalScriptBase) sp low fs err canary data k :=
    env.extend (fun _ h => .inl (.inl (.inl h)))
  have image := pre.copy.code
  have code := pre.copy.alloc
  have exec := pre.copy.exec
  rw [Eval.Copy.copyLocation bias] at image code exec path req runtime ⊢
  have space : Span (withStack live fresh ptr bytes.length) (low + 16) 120 :=
    env.copy.frame.mono fun _ h => .inl (.inl h)
  have frame := (above pre.copy.depth).storeField 16 112 (by decide)
  have item : Span extra (regs 2) 24 := by
    rw [src]
    exact pre.reserved.frame.field 288 24 (by decide)
  have available : UserSpan p.readable (regs 2) 24 := by
    rw [src]
    exact Spend.xSlot access (by decide)
  have outside : DisjointRead (low + 16) 112 (regs 2) 24 := by
    rw [src]
    exact frame.field 288 24 (by decide)
  have liveData : Span extra dest token.data.length := by
    simpa [extra, appending] using (bufferLive buffer).field 0 token.data.length (by omega)
  have permission : UserSpan p.readable dest token.data.length := by
    simpa [UserSpan] using buffer.1.2.1.field 0 token.data.length (by omega)
  have away : DisjointRead (low + 16) 112 dest token.data.length := by
    simpa using (Output.narrow (buffer.apart space).flip
      (by decide : 112 ≤ 120)).field 0 token.data.length (by omega)
  exact StackCopy.fromRequest image code exec pre.copy.frame
    (by simpa using pre.copy.read.field 0 112 (by decide))
    (by simpa using pre.copy.write.field 0 112 (by decide))
    item outside available vec liveData permission away
    (liveOld.mono fun _ h => .inl h)
    (Output.narrow (Heap.Fresh.apart alloc
      (env.copy.frame.mono fun _ h => .inl h)).flip (by decide))
    alloc.1.2.1 (by decide) (by decide) pos size path req runtime

end BtcLean.Impl.ISA.X86.Eval.Payload
