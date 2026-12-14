import BtcLean.Impl.ISA.RV64.EvalPayloadAppendInputs

/-!
  # Runtime interfaces for the second RV64 stack insertion

  The second library copy can be the first one in the run.
  Its stub and target slot are initial data requirements only
  if the second payload has more than one byte. All responses
  use the same function as the first insertion.

  Checked claims:
  * The stub and target survive both reader paths and the first copy.
  * The second library contract protects the two payloads and both
    arrays through the copy.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap : Memory} {s t u v : State} {cap n k : Nat}
  {token item : Script.Token} {op next : UInt8} {tail rest suffix bytes : List UInt8}

open StackCopy (beforeMove bothArrays GrowRuntime GrowDataRuntime GrowRelease GrowthBulk)

/-- For a bulk copy the interpreter starts with a resolved library
entry whose slot is outside each earlier write. -/
def AppendLibrary (p : Permissions) (live : Word → Prop) (bias fn sp : Word)
    (r : Nat → Word) (m : Memory) (n : Nat) : Prop :=
  1 < n → Memmove.Resolved p bias fn m ∧
    Span live (bias + coreRV64MemmovePLTBase) coreRV64MemmovePLT.size ∧
    Span live (bias + coreRV64MemmoveSlot) 8 ∧
    DisjointRead (sp + -112) 112 (bias + coreRV64MemmoveSlot) 8 ∧
    Numeric.SeparateData r sp (bias + coreRV64MemmoveSlot) 8 ∧
    DisjointRead (r 10) 24 (bias + coreRV64MemmoveSlot) 8

/-- For the optional library response the replacement array must
be fresh. Both arrays remain protected until relocation ends. -/
def AppendCopy (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (fn fresh : Word) (n : Nat) (count : Nat := 1) : Prop :=
  1 < n → ∀ array,
    Heap.Fresh (beforeMove live fresh count) p.readable p.writable 0 0 array (48 * count) →
    Memmove.Runtime p (bothArrays live fresh array count) fn response

/-- The original binding and the reached call suffice for the
full-stack helper's library interface, even after reader growth. -/
theorem AppendLibrary.after
    (lib : AppendLibrary p live bias fn sp r m item.data.length)
    (path : ReachedAppend p live response base fn sp buf fresh ptr dest n item.data.length
      ⟨base, r, m⟩ t)
    (steps : CheckedTrace p t u)
    (kept : CopiedReads live r sp m u.mem)
    (write : Span p.writable (sp + -112) 112)
    (copy : AppendCopy p (appending live ptr dest n cap) response fn fresh item.data.length) :
    GrowthBulk p (appending live ptr dest n cap) response bias fn (sp + -112) fresh
      1 item.data.length u.mem := by
  intro many
  obtain ⟨⟨image, exec, access, value, aligned⟩, code, slot, low, safe, away⟩ := lib many
  have same := (kept _ _ slot low safe.1 away).trans (pending_read _ safe.2)
  exact ⟨⟨path.mapped steps image exec code, exec, access, same.trans value, aligned⟩,
    appendPrior _ _ _ _ code, writableApart write exec.2, appendPrior _ _ _ _ slot,
    low, copy many⟩

/-- Insertion into a full array needs two allocation responses, a copy for
longer payloads and one sized delete. The old array is protected
until relocation and excluded from the release's live set. -/
def AppendRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp fresh dest : Word) (n : Nat) (u : State) (count : Nat := 1) : Prop :=
  GrowRuntime p (beforeMove live fresh count) response (base + -0x4b752) (sp + -112) count u ∧
  GrowDataRuntime p live response (base + -0x4b752) (sp + -112) fresh count n u ∧
  AppendCopy p live response fn fresh n count ∧
  GrowRelease p live response (base + -0x4b752) fn (sp + -112) fresh dest count n u

/-- The runtime contracts apply at a second insertion only after the
same responder has supplied every earlier call in this execution. -/
def AppendCalls (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp stop cursor : Word) (r : Nat → Word) (n : Nat) (item : Script.Token)
    (m : Memory) : Prop :=
  ∀ buf fresh ptr dest t u,
    ReachedAppend p live response base fn sp buf fresh ptr dest n item.data.length
      ⟨base, r, m⟩ t →
    CheckedTrace p t u →
    NextCopy base sp stop cursor dest fresh (max n item.data.length) r item t.mem u →
    AppendRuntime p (appending live ptr dest n (max n item.data.length)) response
      base fn sp fresh dest item.data.length u

end BtcLean.Impl.ISA.RV64.Eval.Payload
