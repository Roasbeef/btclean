import BtcLean.Impl.ISA.RV64.VerifyReturnBoth

/-!
  # RV64 VerifyScript return with the saved numeric stack

  The selected scriptSig ends in a positive constant after an
  optional OP_NOP prefix. The locking script consists of OP_NOPs.
  With P2SH enabled, Core copies the stack, then checks whether
  a nonempty witness is unexpected.

  Checked claims:
  * The linked calls, with four allocation and four delete
    responses, return the independent selected-input verdict.
  * The caller receives its saved registers, the optional status
    and the original contents of every protected live range.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Numeric (owned own Success Both ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word}
  {bias sp low guard fn canary data stop buf fresh dst ptr a : Word} {count n k : Nat} {op : UInt8}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {flags : Script.Flags} {witness : List (List UInt8)} {remaining : Word → Prop}

/-- Four allocation responses on the actual path supply the
addresses that sized delete can release. No verdict is supplied. -/
def ReleaseBothInput (p : Permissions) (live remaining : Word → Prop) (fn : Word)
    (response : State → Option State) (bias sp low : Word) (r : Nat → Word) (m : Memory) : Prop :=
  ∀ s t u v w start buf fresh dst ptr,
    Memset.Via p fn response [sp + 217, sp + 258]
      ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s →
    Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t →
    Number.Allocation live p buf → StackMove.Allocation (owned live buf) p fresh →
    ViaNew p (betweenCalls (sourceLive live buf fresh) sp) response
      (bias + coreRV64OperatorNewBase) (bias + coreRV64VerifyScriptBase + 748)
      sp 24 dst t u → StackMove.Allocation (sourceLive live buf fresh) p dst →
    ViaNew p (betweenCalls (vectorLive live buf fresh dst) sp) response
      (bias + coreRV64OperatorNewBase) (bias + coreRV64VerifyScriptBase + 772)
      sp 1 ptr u v → Number.Allocation (vectorLive live buf fresh dst) p ptr →
    Memset.Via p fn response [sp + 345, sp + 386] v w →
    CheckedTrace p w start → start.pc = bias + coreRV64VerifyScriptBase + 380 →
    BothReleases p remaining response (bias + coreRV64VerifyScriptBase) sp buf fresh dst ptr start

/-- With P2SH enabled the verifier returns scriptCheck for a
positive input and one through 201 locking OP_NOPs. It reports
success or an unexpected witness and restores the caller after
the four sized delete calls. -/
theorem returns_savedNops {input : TxIn} {coin : Coin} {coins : List Coin} {tx : Tx} {i : Nat}
    {pk finish : Word} {k : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (picked : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (pkScript : coin.output.scriptPubKey.code.val = List.replicate (k + 1) 97)
    (sig : input.scriptSig.code.val = List.replicate count 97 ++ [op])
    (limit : count ≤ 201) (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (off : r 13 &&& 32 = 0)
    (unlock : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 10)
      data stop input.scriptSig.code.val)
    (apart : DisjointRead (child sp + -112) 112 (r 10) 32)
    (readable : Span p.readable data (count + 1))
    (read : DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4)
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (h : Legacy p live remaining m bias sp low guard r)
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11)
      pk finish (List.replicate (k + 1) 97))
    (size : k < 201) (canRead : Span p.readable pk (k + 1))
    (object : Protected live sp low (r 15) (r 11) 32)
    (script : Protected live sp low (r 15) pk (k + 1))
    (reader : Span live (bias + coreRV64EvalScriptBase + 0xa50a) coreRV64GetOp.size)
    (table : Protected live sp low (r 15)
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (link : r 1 &&& ~~~1 = r 1)
    (suffix : Suffix p live remaining m bias sp low guard r flags (tx.inputWitness i))
    (onFlag : flags.p2sh = true)
    (heap : UnlockHeap p live fn response bias sp low guard r m)
    (copy : CopyVectorRuntime p live response bias fn sp low r m)
    (payload : CopyByteRuntime p live response bias fn sp low r m)
    (release : ReleaseBothInput p live remaining fn response bias sp low r m) :
    ∃ s t u v w z buf fresh dst ptr,
      Memset.Via p fn response [sp + 217, sp + 258]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s ∧
      Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t ∧
      Success p live s.regs s.mem low (child sp) n buf fresh t ∧
      Unlocked live bias sp low guard canary r m input.scriptSig.code.val buf fresh t ∧
      ViaNew p (betweenCalls (sourceLive live buf fresh) sp) response
        (bias + coreRV64OperatorNewBase) (bias + coreRV64VerifyScriptBase + 748)
        sp 24 dst t u ∧ StackMove.Allocation (sourceLive live buf fresh) p dst ∧
      ViaNew p (betweenCalls (vectorLive live buf fresh dst) sp) response
        (bias + coreRV64OperatorNewBase) (bias + coreRV64VerifyScriptBase + 772)
        sp 1 ptr u v ∧ Number.Allocation (vectorLive live buf fresh dst) p ptr ∧
      Memset.Via p fn response [sp + 345, sp + 386] v w ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 w ∧
      CheckedTrace p w z ∧
      Decision (bias + coreRV64VerifyScriptBase) sp guard r z.mem
        (Script.scriptCheck flags coins i tx) z ∧
      ThroughBoth p remaining response (bias + coreRV64VerifyScriptBase) sp buf fresh dst ptr z
        (Returned r remaining m sp low (Script.scriptCheck flags coins i tx)
          (finalCode (Script.scriptCheck flags coins i tx))) := by
  obtain ⟨s, t, u, v, w, z, buf, fresh, dst, ptr, path, first, run, done, unlocked,
      vector, vec, copied, alloc, fills, call, trace, decision, text, cleanup,
      ⟨header, shadow, original, saved⟩, null, keep⟩ :=
    decideSavedNumber ordered picked spent pkScript sig limit pos bound opcode
      loaded frames env runtime ready stack off unlock apart readable read num h
      locking size canRead object script reader table link suffix onFlag heap copy payload
  have ⟨_, _, _, byte, item, _⟩ := done
  have one : OneItem p z.mem sp fresh buf 1 := by
    have aligned := item.2.2.1
    exact ⟨singleHeader header, item.1.1, item.1.2.1, by omega,
      original.1.1, original.1.2.2⟩
  have safe := numberOutside num (h.frame.mono h.subset) (fun _ x => .inl (.inl x)) vec
  have slot := positiveSlot h.subset env h.status item
  have align := vec.2.2.1
  obtain ⟨start, a, b, c, d, before, dest, copyData, copyHeader, data, elem, last, out,
      tail, ret, step, pc, regs, verdict, status, preserved⟩ :=
    returnBoth cleanup text.1 text.2.1 decision shadow null one item vec.1.2.1
      (by omega) saved.1.1 saved.1.2.2 alloc.1.1 vec.1.1 byte.1.1 slot safe.2.2
      (fun start prefixPath => release s t u v w start buf fresh dst ptr path run byte item
        vector vec copied alloc fills (trace.trans prefixPath))
  refine ⟨s, t, u, v, w, z, buf, fresh, dst, ptr, path, first, run, done, unlocked,
    vector, vec, copied, alloc, fills, call, trace, decision, start, a, b, c, d, before,
    dest, copyData, copyHeader, data, elem, last, out, tail, ret, step, pc, regs, verdict,
    status, ?_⟩
  intro addr len protectedRead
  rw [preserved.read protectedRead.1,
    ← keep addr len ⟨protectedRead.1.mono h.subset, protectedRead.2⟩]
  by_cases absent : r 15 = 0
  · rw [report, ite_eq_left absent]
  rw [report, ite_eq_right absent, (protectedRead.2.2.2.2 absent).read_store]

end BtcLean.Impl.ISA.RV64.Verify
