import BtcLean.Impl.ISA.X86.EvalPayloadNextInputs

/-!
  # A potential second reader allocation on x86-64

  The old buffer is non-null, so growth needs a sized delete.
  The fresh buffer must be separate from the whole protected region,
  including the slots the allocator can use for its own spills.

  Checked claims:
  * The actual new and delete requests are the only external obligations.
  * The replacement buffer is fresh for the next stack insertion.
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

/-- At a reached request for a larger vector the runtime supplies
fresh storage, then releases the old allocation at the linked call.
Both responses preserve the live set. Delete keeps the copied bytes. -/
def Growth (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp low old : Word) (cap : Nat) (start : State) : Prop :=
  ∀ s, Reaches start s → s.pc = newPC (base + 0xd3b0) →
    Mapped (newPC (base + 0xd3b0)) coreAMD64OperatorNew s.mem → s.regs 4 = sp - 96 - 8 →
    readLE s.mem (s.regs 4) 8 = base + 0xd3b0 + 409 →
    ∀ n, cap < n → n < 2 ^ 31 → s.regs 7 = word n →
      ∃ t, response s = some t ∧ GetOp.Resumes (readerLive live low) s t ∧
        Heap.Fresh live (UserPermit p.readable) (UserPermit p.writable) old cap (t.regs 0) n ∧
        GetOp.Releases response (readerLive live low) (base + 0xd3b0) (sp - 96) old cap
          t (t.regs 0) n

/-- The stronger freshness condition implies the linked reader's
allocator contract, allowing both spill words to be overwritten. -/
theorem Growth.reader (runtime : Growth p live response base sp low old cap s) :
    GetOp.Allocator response (readerLive live low) (UserPermit p.readable) (UserPermit p.writable)
      (base + 0xd3b0) (sp - 96) old cap s := by
  intro call reached pc image top link n pos bound size
  obtain ⟨back, reply, kept, fresh, free⟩ :=
    runtime call reached pc image top link n pos bound size
  exact ⟨back, reply, kept, ⟨⟨fresh.1.1, fresh.1.2.1,
    fresh.1.2.2.mono fun _ outside h => outside h.1⟩, fresh.2⟩, free⟩

/-- Deterministic responses identify the published pointer with the
fresh storage returned by the reached operator new request. -/
theorem Growth.replacement (runtime : Growth p live response base sp low old cap s)
    (path : GetOp.ViaGrowth p (readerLive live low) response (base + 0xd3b0) (sp - 96)
      old cap ptr n s t)
    (large : cap < n) (bound : n < 2 ^ 31) :
    DataAllocation live p ptr n ∧ DisjointRead ptr n old cap := by
  obtain ⟨_, back, ⟨call, next, run, pc, image, _, top, link, size, reply, _, ptr, _⟩, _⟩ := path
  rw [pc] at image
  obtain ⟨answer, result, _, fresh, _⟩ :=
    runtime call run.reaches pc image top (by rw [top]; exact link) n large bound size
  rw [← ptr, Option.some.inj (reply.symm.trans result)]
  exact ⟨⟨fresh.1, fresh.2.1, fresh.2.2.1, fresh.2.2.2.1,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩,
    fresh.2.2.2.2⟩

/-- The data actually returned by any read fit the signed bound
already established for the represented suffix. -/
theorem payloadBound (view : ScriptRange m data stop suffix) :
    (Output.payload suffix).length < 2 ^ 31 := by
  have h := view.bound
  cases suffix with
  | nil => exact Nat.zero_lt_succ _
  | cons op tail =>
    simp only [Output.payload, Scan.read]
    cases parsed : Script.Token.read op tail with
    | none => exact Nat.zero_lt_succ _
    | some pair =>
      obtain ⟨token, rest⟩ := pair
      have eq := congrArg List.length (Script.Token.read_consumes parsed).2.1
      rw [List.length_append, List.length_drop] at eq
      change token.data.length < 2 ^ 31
      simp only [List.length_cons] at h
      omega

end BtcLean.Impl.ISA.X86.Eval.Payload
