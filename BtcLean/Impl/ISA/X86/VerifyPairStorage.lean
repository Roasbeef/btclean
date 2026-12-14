import BtcLean.Impl.ISA.X86.VerifyPairDestroy
import BtcLean.Impl.ISA.X86.EvalPayloadBuffer

/-!
  # The two x86-64 payloads in the verifier destructor

  The checker frees the lower payload first, then the upper payload,
  then the array itself. Each response need preserve only storage
  that will still be live.

  Checked claims:
  * The three allocations are disjoint from the caller and from each other.
  * The first release retains the second payload and the array.
  * Each released allocation falls outside the corresponding live set.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m heap out : Memory} {f : Flags}
  {base sp fs canary ret array ptr address buf cap err code : Word} {ok : Bool}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {n k : Nat}

open StackCopy (DataAllocation)
open Eval.Payload (withBuffer bufferLive freshPrior)

/-- The two nonempty payloads and the array have separate storage.
The original payload precedes the array allocation. -/
def PairOwned (p : Permissions) (live : Word → Prop) (array ptr address : Word)
    (n k : Nat) : Prop :=
  0 < n ∧ 0 < k ∧ DataAllocation live p ptr n ∧
    DataAllocation (withBuffer live ptr n) p array 48 ∧
    DataAllocation (withBuffer (withBuffer live ptr n) array 48) p address k

/-- Shrinking the caller footprint leaves the same three disjoint allocations. -/
theorem PairOwned.restrict {remaining : Word → Prop}
    (owned : PairOwned p live array ptr address n k) (sub : ∀ a, remaining a → live a) :
    PairOwned p remaining array ptr address n k := by
  obtain ⟨pos, more, first, block, second⟩ := owned
  exact ⟨pos, more, freshPrior first sub, freshPrior block (fun a h => h.imp_left (sub a)),
    freshPrior second (fun a h => h.imp_left (fun x => x.imp_left (sub a)))⟩

/-- The first payload alone can be released at the first delete.
At the second delete the second payload can be released as well.
The final delete can overwrite the array without losing caller data. -/
theorem PairOwned.spans (owned : PairOwned p live array ptr address n k) :
    let block := withBuffer live array 48
    let both := withBuffer block address k
    Span both array 48 ∧ Span both address k ∧ Span block array 48 ∧
    Span (fun x => ¬both x) ptr n ∧ Span (fun x => ¬block x) address k ∧
    Span (fun x => ¬live x) array 48 := by
  obtain ⟨_, _, first, head, second⟩ := owned
  have arrayLive : DataAllocation live p array 48 := freshPrior head fun _ h => .inl h
  have latter : DataAllocation (withBuffer live array 48) p address k :=
    freshPrior second (fun _ h => h.imp_left .inl)
  have held := bufferLive arrayLive
  have gap := head.apart (bufferLive first)
  have apart := second.apart ((bufferLive first).mono fun _ h => .inl h)
  refine ⟨held.mono (fun _ h => .inl h), bufferLive latter, held,
    ⟨first.2.1.1, ?_⟩, ⟨latter.2.1.1, latter.1.2.2.2⟩, arrayLive.2.1.1, arrayLive.1.2.2.2⟩
  intro i hi member
  rcases member with (old | slot) | byte
  · exact first.1.2.2.2 i hi old
  · exact (Nat.not_lt_of_ge (gap i hi)) slot
  · exact (Nat.not_lt_of_ge (apart i hi)) byte

/-- The verifier requires runtime responses only for the three
ordered deletes reached on this path. Both payload calls share the
same return address. Each request has its own pointer and size. -/
def PairReleases (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp array ptr address : Word) (n k : Nat) (s : State) : Prop :=
  let block := withBuffer live array 48
  let both := withBuffer block address k
  (Span (fun x => ¬both x) ptr n →
    ∀ call, Request p base sp 798 ptr (word n) s call →
      ∃ t, response call = some t ∧ GetOp.Resumes both call t) ∧
  ∀ t, ViaDelete p both response base sp 798 ptr (word n) s t → t.pc = base + 798 →
    (Span (fun x => ¬block x) address k →
      ∀ call, Request p base sp 798 address (word k) t call →
        ∃ u, response call = some u ∧ GetOp.Resumes block call u) ∧
    ∀ u, ViaDelete p block response base sp 798 address (word k) t u → u.pc = base + 798 →
      Span (fun x => ¬live x) array 48 →
      ∀ call, Request p base sp 836 array 48 u call →
        ∃ back, response call = some back ∧ GetOp.Resumes live call back

end BtcLean.Impl.ISA.X86.Verify
