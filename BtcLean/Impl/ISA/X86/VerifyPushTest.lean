import BtcLean.Impl.ISA.X86.EvalPayloadReturn
import BtcLean.Impl.ISA.X86.VerifyZeroSpend
import BtcLean.Impl.ISA.X86.VerifyNumberReads

/-!
  # The x86-64 verifier tests the copied payload

  The verifier resumes only after the interpreter releases its
  private reader vector. It tests all the bytes of the independent
  stack item, including the sign bit of the last byte.

  Checked claims:
  * The three allocations, copy, reader release and RET preserve
  *   the mapped caller and both template helpers.
  * The linked stack test branches on castToBool of the original bytes.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Effects)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary ret data stop buf fresh : Word} {s t u v : State}
  {live remaining : Word → Prop} {response : State → Option State}
  {op : UInt8} {n count : Nat} {flags : BtcLean.Script.Flags} {items : List (List UInt8)}
  {token : Script.Token} {tail : List UInt8} {ptr move a base : Word} {bytes : List UInt8}

open BtcLean.Impl.ISA.Tokenizer (word)

open Eval.Payload (readerSpan textAway retainPrior)

/-- The second interpreter executed its runtime calls and the checked
RET. The two remaining allocations hold the copied bytes. -/
def Pushed (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias move sp low fs err buf fresh ptr : Word) (bytes : List UInt8) (s t : State) : Prop :=
  (∃ back last, Eval.Payload.Calls p live response (bias + coreAMD64EvalScriptBase)
    move sp low buf fresh ptr bytes.length s back ∧ CheckedTrace p back last ∧
    firstDecode (parcels last.mem last.pc) 15 = some (.ret, 1) ∧ CheckedStep p last t) ∧
  StackMove.Allocation live p fresh ∧
  StackCopy.DataAllocation (StackCopy.withHeader live fresh) p ptr bytes.length ∧
  Eval.Payload.Success live s.regs sp low fs err (bias + coreAMD64VerifyScriptBase + 523)
    fresh ptr bytes s.mem t

variable {err : Word}

/-- A live executable image survives the reader, both allocations,
the optional bulk copy, the reader release and the checked return. -/
theorem Pushed.mapped {code : Array (BitVec 8)}
    (h : Pushed p live response bias move sp low fs err buf fresh ptr bytes s t)
    (write : UserSpan p.writable (low + 16) 120)
    (mapped : Mapped a code s.mem) (ex : UserSpan p.executable a code.size)
    (span : Span live a code.size) : Mapped a code t.mem := by
  obtain ⟨_, _, ⟨_, _, first, copy, del⟩, path, _, step⟩ := h.1
  have gap := textAway write ex
  unfold Eval.Payload.Allocated at first
  have initial := first.mapped mapped ex (readerSpan span (Output.narrow gap (by decide)))
  have keep := retainPrior fresh ptr bytes.length span (Output.narrow gap (by decide))
  exact Eval.preserve (path.tail step) (del.mapped (copy.mapped initial ex span) ex keep) ex

/-- The verifier's stack header now points to the sole item with
capacity exactly equal to the token's byte length. -/
theorem Pushed.item (h : Pushed p live response bias move sp low fs err buf fresh ptr bytes s t)
    (call : EvalCall base sp fs r 523 (r 6) 2304 s) :
    OneItem p t.mem sp fresh ptr (word bytes.length) := by
  obtain ⟨_, _, _, _, _, dst, _⟩ := call
  obtain ⟨_, alloc, _, _, _, _, _, header, item, _⟩ := h
  rw [dst] at header
  exact ⟨alloc.1.1, alloc.1.2.1, singleLimit header, item.1.1, item.1.2.2⟩

/-- The verifier scans the copied stack item and selects the branch
corresponding to the original payload's Script truth value. -/
theorem Pushed.test
    (h : Pushed p live response bias move sp low fs (r 9) buf fresh ptr bytes s t)
    (call : EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r 523 (r 6) 2304 s)
    (bound : bytes.length ≤ 520)
    (read : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (mapped : Mapped (bias + coreAMD64VerifyScriptBase) truthCode t.mem)
    (ex : UserSpan p.executable (bias + coreAMD64VerifyScriptBase) truthCode.size) :
    CheckedArrives p t (TopChoice (bias + coreAMD64VerifyScriptBase) sp fs (r 9) fresh
      (fresh + 24) t.mem (Script.castToBool bytes)) := by
  obtain ⟨pc, regs, flags, heap, seg⟩ := t
  obtain ⟨_, _, top, bp, status, dst, _⟩ := call
  obtain ⟨_, alloc, storage, ret, thread, ⟨rsp, _, rbp, _, _, _, errReg⟩,
    ok, header, ⟨⟨start, stop, _⟩, contents⟩, _⟩ := h
  dsimp only at ret thread rsp rbp errReg ok header start stop contents mapped ⊢
  subst pc seg
  rw [dst] at header
  rw [top, BitVec.add_assoc] at rsp
  have fit := storage.2.2.2.1
  have view : ScriptRange heap ptr (ptr + word bytes.length) bytes := by
    refine ⟨?_, by omega, contents⟩
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show bytes.length < 2 ^ 64 by
      omega), Nat.mod_eq_of_lt fit]
  exact singleItem mapped read write rsp (rbp.trans bp) (errReg.trans status) ok
    header alloc.1.2.1 start stop view storage.1.2.1 ex

end BtcLean.Impl.ISA.X86.Verify
