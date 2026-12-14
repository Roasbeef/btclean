import BtcLean.Impl.ISA.X86.EvalPayloadReadAgain

/-!
  # The second x86-64 reader returns to the interpreter

  The result covers a fitting payload, an opcode without data,
  a malformed token and a larger complete push.

  Checked claims:
  * The capacity comparison selects reuse or linked allocation and release.
  * Both paths reach RET with the actual result and the first stack item.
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

/-- When the payload fits, only checked steps precede RET. Otherwise
operator new supplies the published replacement pointer and sized
delete receives the exact old pointer and capacity. -/
def SecondPath (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp low buf : Word) (cap : Nat) (dest : Word) (n : Nat) (call t : State) : Prop :=
  ∃ before,
    (if n ≤ cap then dest = buf ∧ CheckedTrace p call before
     else buf ≠ 0 ∧ DisjointRead dest n buf cap ∧
       GetOp.ViaGrowth p (readerLive live low) response (base + 0xd3b0) (sp - 96)
         buf cap dest n call before) ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
    CheckedStep p before t

/-- The interpreter recovers both counters, its original prevector
pointer and the first item after reading any second token. -/
theorem Following.readSecond
    (state : Following p live base sp low fs err ret cursor stop buf fresh ptr r bytes m loop)
    (args : SecondCall base sp fs cursor stop buf bytes.length suffix loop call)
    (path : CheckedTrace p loop call)
    (env : Inputs p live loop.mem r base sp low fs err canary cursor suffix.length)
    (reader : Reader p loop.mem base sp fs cursor suffix.length)
    (view : ScriptRange loop.mem cursor stop suffix)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (script : DisjointRead sp 1848 cursor suffix.length)
    (safe : DisjointRead sp 1848 (fs + 40) 8)
    (target : (base + 533).toNat < 2 ^ 47)
    (bufFresh : DataAllocation live p buf bytes.length)
    (alloc : StackMove.Allocation (withBuffer live buf bytes.length) p fresh)
    (storage : DataAllocation (withHeader (withBuffer live buf bytes.length) fresh)
      p ptr bytes.length)
    (runtime : bytes.length < (Output.payload suffix).length →
      Growth p (withStack live fresh ptr bytes.length) response base sp low buf bytes.length call) :
    ∃ dest t,
      SecondPath p (withStack live fresh ptr bytes.length) response base sp low buf
        bytes.length dest (Output.payload suffix).length call t ∧
      ReadBack p live base sp low fs err ret cursor stop dest fresh ptr
        (max bytes.length (Output.payload suffix).length) r bytes suffix m t := by
  have liveBuf := (liveStack bufFresh alloc storage).1
  have nextEnv : Inputs p (withStack live fresh ptr bytes.length) loop.mem r
      base sp low fs err canary cursor suffix.length :=
    env.extend fun _ h => .inl (.inl h)
  obtain ⟨before, t, route, dec, step, addr, tls, restored, keep, read, result⟩ :=
    args.read path nextEnv reader access write script safe target liveBuf runtime
  obtain ⟨_, _, ⟨_, bp, obj⟩, frame, _, _⟩ := state
  obtain ⟨⟨_, child, it, _, dst, vec, _, _, rbp, scriptReg⟩, area, _, link, _, _, push⟩ := args
  rw [area, vec] at keep
  rw [it, dst] at read
  have preserved := readKeeps env.copy.depth push liveBuf keep
  have current := frame.after env safe bufFresh alloc storage preserved
  have regs : Live sp (r 6) t.regs := by
    obtain ⟨top, _, saved, script, _⟩ := restored
    exact ⟨by rw [top, child, BitVec.sub_add_cancel], saved.trans (rbp.trans bp),
      script.trans (scriptReg.trans obj)⟩
  unfold GetOp.VectorPath at route
  by_cases fits : (Output.payload suffix).length ≤ bytes.length
  · rw [ite_eq_left fits] at route
    rw [max_eq_left fits]
    rw [ite_eq_left fits, vec] at result
    exact ⟨buf, t, ⟨before, by rw [ite_eq_left fits]; exact ⟨rfl, route⟩, dec, step⟩,
      addr.trans link, tls, regs, current, read, liveBuf, result⟩
  rw [ite_eq_right fits] at route
  rw [ite_eq_right fits, vec] at result
  obtain ⟨replacement, _, vector⟩ := result
  rw [vector.1.1] at route
  have large := Nat.lt_of_not_le fits
  obtain ⟨fresh, separate⟩ := (runtime large).replacement route large (payloadBound view)
  rw [max_eq_right large.le]
  exact ⟨replacement, t, ⟨before, by rw [ite_eq_right fits]; exact ⟨bufFresh.1.1, separate, route⟩,
    dec, step⟩,
    addr.trans link, tls, regs, current, read, fresh, vector⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
