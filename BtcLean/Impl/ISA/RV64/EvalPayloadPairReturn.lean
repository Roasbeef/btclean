import BtcLean.Impl.ISA.RV64.EvalPayloadPairFinish
import BtcLean.Impl.ISA.RV64.EvalPayloadSecondGrowth
import BtcLean.Impl.ISA.Spend.PushSequence

/-!
  # Two nonempty pushes in the linked RV64 base interpreter

  EvalScript pushes both values before the caller tests the top
  element for truth. A false top still gives a successful interpreter
  return. The stack order in the C++ array runs from bottom to top.

  Checked claims:
  * For two complete nonempty payloads of up to 520 bytes each, the
    linked execution reaches the checked interpreter return.
  * The reader may grow or reuse storage. Its last release passes
    the larger length, even when the second payload is shorter.
  * Both surviving stack entries agree with the independent evaluator.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (beforeMove bothArrays afterMove)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap n k j : Nat}
  {token item : Script.Token} {op next : UInt8} {tail rest suffix bytes payload : List UInt8}

/-- The checked path includes both reader calls, both insertions and
the release of the first 24-byte array during stack growth. The
caller retains the allocation facts for both items and their array. -/
def ReachedPair (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp ptr dest array addr : Word) (n k : Nat) (s v : State) : Prop :=
  ∃ buf fresh t u,
    ReachedAppend p live response base fn sp buf fresh ptr dest n k s t ∧
    CheckedTrace p t u ∧
    ViaAppend p (appending live ptr dest n (max n k)) response base fn sp fresh dest array addr
      k u v ∧
    Heap.Fresh live p.readable p.writable 0 0 ptr n ∧
    Heap.Fresh (withBuffer live ptr n) p.readable p.writable 0 0 dest (max n k) ∧
    Heap.Fresh (beforeMove (appending live ptr dest n (max n k)) fresh 1)
      p.readable p.writable 0 0 array 48 ∧
    Heap.Fresh (bothArrays (appending live ptr dest n (max n k)) fresh array 1)
      p.readable p.writable 0 0 addr k

/-- The runtime owes a response only for the reached reader release.
It may overwrite the entire reader and the retired helper frame. -/
def PairCleanup (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp : Word) (n k : Nat) (s : State) : Prop :=
  ∀ ptr dest array addr v,
    ReachedPair p live response base fn sp ptr dest array addr n k s v →
    Span (fun a => ¬retainedPair live sp ptr array addr n k a) dest (max n k) →
    Span (fun a => ¬retainedPair live sp ptr array addr n k a) (sp + -112) 112 →
    Releases p (retainedPair live sp ptr array addr n k) response base sp dest (max n k) v

/-- From the linked interpreter entry, exactly two complete pushes
return true with both payloads in the same order as the independent
base evaluator, which lists the top item first. -/
theorem returns_pair
    (prog : Program p m (bias + coreRV64EvalScriptBase) sp guard canary r data stop (op :: tail))
    (env : Inputs p live m (bias + coreRV64EvalScriptBase) sp guard data (op :: tail).length)
    (copy : Eval.Copy.Inputs p live m r (bias + coreRV64EvalScriptBase) sp guard canary)
    (maximum : Span live (bias + coreRV64EvalScriptBase + -0x4b752 + 0x2f9a5a#64)
      coreRV64VectorMax.size)
    (readable : Span p.readable data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000) (off : r 12 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, next :: rest))
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (readNext : Script.Token.read next rest = some (item, []))
    (positive : 0 < item.data.length) (limit : item.data.length ≤ 520)
    (runtime : Runtime p live response (bias + coreRV64EvalScriptBase) sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩)
    (allocations : Allocations p live response (bias + coreRV64EvalScriptBase) sp
      token.data.length ⟨bias + coreRV64EvalScriptBase, r, m⟩)
    (lib : Library p live response bias fn sp r m token.data.length)
    (object : Span live (r 11) 32) (low : DisjointRead (sp + -112) 112 (r 11) 32)
    (stack : DisjointRead (r 10) 24 (r 11) 32)
    (away : DisjointRead (r 10) 24 data (op :: tail).length)
    (growth : Growth p live response (bias + coreRV64EvalScriptBase) fn sp token.data.length
      item.data.length ⟨bias + coreRV64EvalScriptBase, r, m⟩)
    (tables : AppendTables p live m (bias + coreRV64EvalScriptBase) sp r)
    (library : AppendLibrary p live bias fn sp r m item.data.length)
    (calls : AppendCalls p live response (bias + coreRV64EvalScriptBase) fn sp stop
      (data + word token.byteSize) r token.data.length item m)
    (cleanup : PairCleanup p live response (bias + coreRV64EvalScriptBase) fn sp
      token.data.length item.data.length ⟨bias + coreRV64EvalScriptBase, r, m⟩) :
    let base := bias + coreRV64EvalScriptBase
    let n := token.data.length
    let k := item.data.length
    (∀ flags checker, Script.eval flags .base checker 0 (op :: tail) [] =
      .ok [item.data, token.data]) ∧
    ∃ ptr dest array addr v back,
      ReachedPair p live response base fn sp ptr dest array addr n k ⟨base, r, m⟩ v ∧
      ViaDelete p (retainedPair live sp ptr array addr n k) response base sp dest (max n k) v back ∧
      Returns p back (PairSuccess live r sp ptr array addr token.data item.data m) := by
  refine ⟨?_, ?_⟩
  · intro flags checker
    exact Spend.eval_pushSequence flags checker (Spend.PushSequence.cons parse pos size
      (Spend.PushSequence.cons readNext positive limit Spend.PushSequence.nil)) small (by simp)
  obtain ⟨buf, fresh, ptr, dest, t, u, array, addr, v, reached, steps, _, _, _, first, reader,
    via, larger, last, _, _, pair, state, _, endAt⟩ :=
    secondGrowth prog env copy maximum readable small off parse pos size readNext positive limit
      runtime allocations lib object low stack away growth tables library calls
  have path : ReachedPair p live response (bias + coreRV64EvalScriptBase) fn sp ptr dest array addr
      token.data.length item.data.length ⟨bias + coreRV64EvalScriptBase, r, m⟩ v :=
    ⟨buf, fresh, t, u, reached, steps, via, first, reader, larger, last⟩
  have free := (pairStorage env.child first reader larger last).2.2.2
  obtain ⟨back, release, ret⟩ :=
    finishPair prog env copy first reader larger last pair state endAt
      (cleanup _ _ _ _ _ path free (pairFreeFrame _ _ _ _ _ env.child))
  exact ⟨ptr, dest, array, addr, v, back, path, release, ret⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
