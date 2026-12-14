import BtcLean.Impl.ISA.X86.EvalPayloadBuffer
import BtcLean.Impl.ISA.X86.EvalPayloadReady

/-!
  # Preserving the linked x86-64 memmove import

  There is no import assumption on the single-byte path. The bulk
  path reads a relocated jump slot after the reader has run.

  Checked claims:
  * The reader's allocation preserves the loaded stub and jump slot.
  * Checked insertion and its responses preserve live executable bytes.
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

open BtcLean.Impl.ISA.SpendImages

/-- The caller supplies a resolved import only for multi-byte payloads.
The copy response has to protect the buffer and acquired header. -/
def Library (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low err : Word) (r : Nat → Word) (m : Memory) (n : Nat) : Prop :=
  1 < n → Memmove.Resolved p bias fn m ∧
    Span live (bias + coreAMD64MemmovePLTBase) coreAMD64MemmovePLT.size ∧
    Span live (bias + coreAMD64MemmoveSlot) 8 ∧
    DisjointRead low 136 (bias + coreAMD64MemmoveSlot) 8 ∧
    Numeric.SeparateData r sp err (bias + coreAMD64MemmoveSlot) 8 ∧
    ∀ buf, DataAllocation live p buf n →
      ∀ header, StackMove.Allocation (withBuffer live buf n) p header →
        Memmove.Runtime p (withHeader (withBuffer live buf n) header) fn response

/-- The actual call from EvalScript sees the slot and executable
import originally supplied by the loader. -/
theorem Library.after (lib : Library p live response bias fn sp low err r m n)
    (run : Allocated p live response base sp low buf n ⟨base, r, f, m, fs⟩ t)
    (env : Inputs p live m r base sp low fs err canary data k)
    (frame : Framed (pending err (r 9) m) heap sp 1848) (keep : Kept live low sp heap t.mem)
    (reader : DataAllocation live p buf n) :
    StackCopy.Bulk p (withBuffer live buf n) response bias fn (low + 16) n t.mem := by
  intro many
  obtain ⟨⟨mapped, exec, access, value, bit⟩, code, slot, gap, safe, runtime⟩ := lib many
  have same := (keep.external slot gap safe.1).trans ((frame _ _ safe.1).trans
    (pending_read m safe.2))
  unfold Allocated at run
  exact ⟨⟨run.mapped mapped exec (env.liveText code exec), exec, access, same.trans value, bit⟩,
    code.mono (fun _ h => .inl h), Output.narrow (textAway env.copy.write exec) (by decide),
    slot.mono (fun _ h => .inl h), gap.storeField 16 112 (by decide), runtime buf reader⟩

/-- The linked stack copy performs both allocations and the selected
copy branch, then executes the actual RET. -/
def Insertion (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn low buf fresh ptr : Word) (n : Nat) (s t : State) : Prop :=
  ∃ u before, StackCopy.Calls p (withBuffer live buf n) response (base + 1094 + -0x677e6)
      fn (low + 16) buf fresh ptr n s u ∧ CheckedTrace p u before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧ CheckedStep p before t

/-- The checked copy and each runtime transition preserve live executable text. -/
theorem Insertion.mapped {code : Array (BitVec 8)}
    (run : Insertion p live response base fn low buf fresh ptr n s t)
    (image : Mapped a code s.mem) (ex : UserSpan p.executable a code.size)
    (span : Span live a code.size) : Mapped a code t.mem := by
  obtain ⟨u, before, ⟨after, ⟨mid, header, data⟩, copy⟩, path, _, step⟩ := run
  have old : Span (withBuffer live buf n) a code.size := span.mono (fun _ h => .inl h)
  have both := StackCopy.priorLive fresh old
  have loaded := data.mapped (header.mapped image ex old) ex both
  apply preserve (path.tail step) _ ex
  unfold StackCopy.ViaCopy at copy
  split at copy
  · exact preserve copy loaded ex
  obtain ⟨back, ⟨call, trace, _, _, _, _, _, _, resume, _⟩, last⟩ := copy
  exact preserve last (resume.2.2.2.2.mapped both (preserve trace loaded ex)) ex

end BtcLean.Impl.ISA.X86.Eval.Payload
