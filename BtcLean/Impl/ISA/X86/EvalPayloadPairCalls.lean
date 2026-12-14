import BtcLean.Impl.ISA.X86.EvalPayloadPairFinish
import BtcLean.Impl.ISA.X86.EvalPayloadTwoReturn

/-!
  # Releasing the final x86-64 reader after two insertions

  The reader can own more bytes than the second payload if
  the first was longer. Its release preserves the two occupied
  slots and both payloads, excluding the old singleton array.

  Checked claims:
  * The helper allocations are fresh for every caller byte, the
    first payload and the reader, even after retiring the old array.
  * The only final response required is for the actual sized delete
    reached after both insertions.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation afterMove)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base bias fn sp low fs err ret data stop canary cursor a : Word}
  {buf fresh ptr dest array address : Word} {op next : UInt8} {token item : Script.Token}
  {tail rest bytes payload : List UInt8} {n k j cap : Nat} {s t u v w : State}
  {response : State → Option State}

/-- The checked paths include both reader calls, the first insertion,
the call to the second insertion, its release and its checked RET.
The four fresh allocation facts retain all the separation conditions. -/
def ReachedPair (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs cursor stop ptr dest array address : Word)
    (n k : Nat) (rest : List UInt8) (s w : State) : Prop :=
  let base := bias + coreAMD64EvalScriptBase
  let cap := max n k
  ∃ buf fresh t u,
    ReachedAppend p live response base fn sp low fs cursor stop buf fresh ptr dest n k rest s t ∧
    CheckedTrace p t u ∧ AppendCall base sp low fs (s.regs 7) (s.regs 6) (fresh + 24) t.mem u ∧
    ViaAppend p live response (bias + coreAMD64StackCopyBase) fn low fresh ptr dest
      array address n k cap u w ∧
    DataAllocation live p ptr n ∧
    DataAllocation (withBuffer live ptr n) p dest cap ∧
    DataAllocation (appending live fresh ptr dest n cap) p array 48 ∧
    DataAllocation (withBuffer (appending live fresh ptr dest n cap) array 48) p address k

/-- After the old array is released, neither new allocation can
overlap the reader, the first item or any original live byte. -/
theorem pairAllocations
    (larger : DataAllocation (appending live fresh ptr dest n cap) p array 48)
    (second : DataAllocation (withBuffer (appending live fresh ptr dest n cap) array 48)
      p address k) :
    DataAllocation (keeping live ptr dest n cap) p array 48 ∧
    DataAllocation (withBuffer (keeping live ptr dest n cap) array 48) p address k := by
  rw [appending_eq] at larger second
  exact ⟨freshPrior larger fun _ h => .inl h, freshPrior second fun _ h => h.imp_left .inl⟩

/-- After two reached pushes, a sized delete may destroy the entire
reader and use the expired helper frame. It must preserve the two
copied payloads, array, caller and ABI at the reached request. -/
def PairCleanup (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs cursor stop : Word) (n k : Nat) (rest : List UInt8) (s : State) : Prop :=
  ∀ ptr dest array address w,
    let keep := retainedPair live low ptr array address n k
    ReachedPair p live response bias fn sp low fs cursor stop ptr dest array address n k rest s w →
    Span (fun x => ¬keep x) dest (max n k) →
    Span (fun x => ¬keep x) (low + 16) 112 →
    Releases p keep response (bias + coreAMD64EvalScriptBase) sp dest (max n k) w

end BtcLean.Impl.ISA.X86.Eval.Payload
