import BtcLean.Impl.ISA.X86.VerifySplitRuntime
import BtcLean.Impl.ISA.X86.VerifySequencePool

/-!
  # The x86-64 pool across two Core base scripts

  The two EvalScript calls use the same deterministic responder.
  The first reader has been released when the second call starts.
  Each reader can therefore use its own requested size even when
  the two payloads differ in length.

  Checked claims:
  * The reached unlocking insertion assigns payload slot zero
    and moves the allocator counter to one.
  * The second reader preserves the occupied stack. Its insertion
    uses the next payload slot and doubles the one-slot array.
  * The same service answers the final releases.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.Split

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SequencePool (reader headers payload Earlier reader_fresh)
open VerifyWitness (sp low)
open Eval.Payload Eval.Payload.Sequence

set_option maxRecDepth 32768

variable {s t u : State} {m : Memory} {buf old ptr stop : Word} {n : Nat}
  {sig pk bytes : List UInt8} {token : Script.Token}

/-- The resolved import and the runtime copy are available for each
multi-byte unlocking payload. -/
theorem unlockLibrary (h : Supply m 0) :
    PushLibrary permissions live respond 0 move sp low (registers 9) m n := by
  intro _
  refine ⟨h.2, held (by decide +kernel), ?_, fun _ _ _ _ => library _⟩
  exact ⟨held (by decide), separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide),
    fun _ => separate (by decide) (by decide) (by decide)⟩

/-- The first linked invocation starts with no outstanding payloads.
The service handles its reader, one stack slot, payload and cleanup. -/
theorem unlockHeap (h : Supply m 0) (size : n ≤ 520) :
    UnlockPushHeap permissions live respond 0 move sp low 0x6000 registers .unknown m n := by
  intro start trace _
  have init : Supply start.mem 0 := h.frame (fun _ out => trace.frame out)
  exact ⟨firstRead _, init.allocations size, fun _ _ _ _ t _ _ _ _ _ _ _ => readerRelease _ t⟩

/-- Through the unlocking RET and the second CALL, the reached
allocations identify both live addresses and the advanced counter. -/
theorem inherited (h : Supply m 0) (size : bytes.length ≤ 520)
    (path : SplitPath permissions live respond 0 move sp low 0x6000 0xc0ffee
      registers .unknown m old ptr bytes s) :
    old = headers 1 ∧ ptr = payload 0 ∧ Supply s.mem 1 := by
  obtain ⟨a, b, buf, trace, _, pushed, caller, _⟩ := path
  obtain ⟨back, last, ⟨entry, copied, read, add, call, ⟨path, pc, _⟩, reply, _⟩, tail, _, ret⟩ :=
    pushed.1
  have first : Supply a.mem 0 := h.frame (fun _ out => trace.frame out)
  obtain ⟨_, ready⟩ := first.reader size read
  obtain ⟨slots, addr, next⟩ := ready.first add
  exact ⟨slots, addr, (((next.path path).delete pc reply).path (tail.tail ret)).path caller⟩

private theorem newReader (size : bytes.length ≤ 520) (s : State) :
    Eval.Payload.Runtime permissions (occupied live (headers 1) 1 [(payload 0, bytes)])
      respond (0 + coreAMD64EvalScriptBase) sp low s := by
  have earlier : Earlier live [(payload 0, bytes)] := lower.empty.append (by decide) size
  intro call _ pc _ top link n pos bound arg
  exact ⟨_, readAt pc top link arg bound, VerifyPairExample.resumed _ _ _,
    reader_fresh (cap := 0) access (earlier.belowReader (by simp) (by decide : 1 ≤ 2000))
      (by decide) pos bound⟩

/-- The locking read, full-array growth, reader release and
verifier stack releases have responses on every reached call. -/
theorem runtime (h : Supply m 0) (first : bytes.length ≤ 520) (size : token.data.length ≤ 520) :
    SplitRuntime permissions live live respond 0 move sp low 0x6000 0xc0ffee data stop
      registers .unknown m bytes token := by
  intro old ptr s path
  obtain ⟨rfl, rfl, ready⟩ := inherited h first path
  have initial : Supply (⟨0 + coreAMD64EvalScriptBase, s.regs, s.flags, s.mem, 0x6000⟩ :
      State).mem 1 := ready
  refine ⟨⟨newReader first _, ?_, ?_⟩, fun _ _ _ k _ _ _ => stackReleases _ k⟩
  · intro buf t via _
    obtain ⟨rfl, supplied⟩ := initial.reader size via
    exact secondPush supplied first size
  intro buf array ptr last _ _ _ _
  exact readerRelease _ last

end BtcLean.Impl.ISA.X86.Verify.SequencePool.Split
