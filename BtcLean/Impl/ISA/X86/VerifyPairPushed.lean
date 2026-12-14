import BtcLean.Impl.ISA.X86.EvalPayloadPairRun
import BtcLean.Impl.ISA.X86.VerifyPushTest
import BtcLean.Impl.ISA.X86.VerifyPairStorage

/-!
  # Two copied stack items at the x86-64 verifier

  One interpreter call runs both pushes. The outer stack array
  survives the final reader release and contains separate payloads.

  Checked claims:
  * Both surviving allocations and the array are disjoint.
  * The reader may be released at the larger payload length.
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

variable {err dest array address cursor : Word} {payload rest : List UInt8}
  {item : Script.Token} {next : UInt8}

/-- The second interpreter call performs both insertions and
releases the reader at its capacity before returning to the caller.
Both stack items and their enclosing array remain live. -/
def PairPushed (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias move sp low fs err ptr dest array address : Word)
    (bytes payload : List UInt8) (s t : State) : Prop :=
  (∃ cursor stop rest w back last,
    Eval.Payload.ReachedPair p live response bias move sp low fs cursor stop ptr dest array address
      bytes.length payload.length rest s w ∧
    Eval.Payload.ViaDelete p
      (Eval.Payload.retainedPair live low ptr array address bytes.length payload.length)
      response (bias + coreAMD64EvalScriptBase) sp dest (max bytes.length payload.length) w back ∧
    CheckedTrace p back last ∧ firstDecode (parcels last.mem last.pc) 15 = some (.ret, 1) ∧
    CheckedStep p last t) ∧
  PairOwned p live array ptr address bytes.length payload.length ∧
  Eval.Payload.PairSuccess live s.regs sp low fs err (bias + coreAMD64VerifyScriptBase + 523)
    ptr array address bytes payload s.mem t

/-- The separate reader allocation, including its unused suffix,
lies outside the set protected at the final sized delete. -/
theorem PairPushed.reader
    (h : PairPushed p live response bias move sp low fs err
      ptr dest array address bytes payload s t)
    (frame : Span live (low + 16) 112) :
    let cap := max bytes.length payload.length
    StackCopy.DataAllocation (Eval.Payload.withBuffer live ptr bytes.length) p dest cap ∧
      Span (fun x => ¬Eval.Payload.retainedPair live low ptr array address
        bytes.length payload.length x) dest cap := by
  obtain ⟨_, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, data, reader, larger, last⟩, _⟩ := h.1
  obtain ⟨slots, top⟩ := Eval.Payload.pairAllocations larger last
  exact ⟨reader, (Eval.Payload.pairStorage frame data reader slots top).2.2.2⟩

end BtcLean.Impl.ISA.X86.Verify
