import BtcLean.Impl.ISA.RV64.VerifySavedTest

/-!
  # RV64 P2SH-enabled verification through the status decision

  Checked claims:
  * The input, spent output and witness belong to the same index.
  * Four allocation calls produce the source and saved payloads
    and their vector headers. The two interpreter calls and template
    checks reach the branch selected by the independent scriptCheck.
  * Both numbers survive to the decision. Reporting the status and
    releasing the owned memory follow this branch.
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

/-- The linked verifier reaches the branch matching scriptCheck for
a numeric input and a locking script of OP_NOPs with P2SH enabled.
Both stacks are still live before the status and destructor code. -/
theorem decideSavedNumber {input : TxIn} {coin : Coin} {coins : List Coin} {tx : Tx} {i : Nat}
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
    (payload : CopyByteRuntime p live response bias fn sp low r m) :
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
      TemplateText p z.mem (templateLow sp) (bias + coreRV64VerifyScriptBase) verdictCode ∧
      Cleanup p remaining (bias + coreRV64VerifyScriptBase) sp guard canary r z.mem ∧
      SavedNumber sp buf fresh dst ptr n z.mem ∧ readLE z.mem (sp + 104) 8 = 0 ∧
      ∀ a len, Protected live sp low (r 15) a len → readLE z.mem a len = readLE m a len := by
  have enabled := suffix.bit
  rw [onFlag, ite_eq_left rfl] at enabled
  obtain ⟨s, t, u, v, w, mid, buf, fresh, dst, ptr, path, first, run, done, unlocked,
      vector, vec, copied, alloc, fills, call, trace, pc, yes, _, chosen, args, bit, saved,
      both, _, keep⟩ :=
    returnSavedNumber sig limit pos bound opcode loaded frames env runtime ready stack off
      unlock apart readable read num h locking size canRead object script reader table
      enabled heap copy payload
  have ⟨_, _, _, byte, item, _⟩ := done
  obtain ⟨z, tests, result⟩ :=
    testSavedNumber pos bound loaded frames env stack link num h suffix locking canRead
      object script byte item vec alloc pc yes chosen args bit saved both keep
  rw [Spend.scriptCheck_savedNops flags ordered picked spent sig pkScript limit size
    pos bound opcode]
  exact ⟨s, t, u, v, w, z, buf, fresh, dst, ptr, path, first, run, done, unlocked,
    vector, vec, copied, alloc, fills, call, trace.trans tests, result⟩

end BtcLean.Impl.ISA.RV64.Verify
