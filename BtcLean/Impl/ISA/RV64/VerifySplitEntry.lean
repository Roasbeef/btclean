import BtcLean.Impl.ISA.RV64.VerifySplitPass

/-!
  # Stack handoff to the RV64 locking script

  A single complete unlocking push goes through the actual first
  EvalScript call and both pairs of verifier fills. With P2SH off,
  no saved stack copy intervenes.

  Checked claims:
  * The locking call starts with exactly the item computed by
    independent base evaluation of the chosen scriptSig.
  * Its payload, owner and caller frame retain their original values.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp low guard canary fn move data stop : Word}
  {live remaining : Word → Prop} {response : State → Option State}
  {op : UInt8} {tail : List UInt8} {token : Script.Token}

/-- With P2SH disabled, a single unlocking push reaches the locking
call with the actual copied bytes, an empty backup stack, the chosen
witness pointer and all protected regions preserved. -/
theorem reachSplitPush {input : TxIn}
    (sig : input.scriptSig.code.val = op :: tail)
    (parse : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720)
    (off : r 13 &&& 32 = 0) (minimal : r 13 &&& 64 = 0)
    (unlock : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 10) data stop input.scriptSig.code.val)
    (space : child sp = low + 144)
    (readable : Span p.readable data (op :: tail).length)
    (script : Span live data (op :: tail).length)
    (text : Span live (bias + coreRV64EvalScriptBase + 0xa50a) TokenizerImages.coreRV64GetOp.size)
    (maximum : Span live (bias + coreRV64VectorMaxBase) coreRV64VectorMax.size)
    (copy : Zero p live remaining m bias sp guard canary r)
    (lib : PushLibrary p live response bias move sp (r 15) m token.data.length)
    (body : Protected live sp low (r 15) (bias + coreRV64VerifyScriptBase) part.size)
    (stub : Protected live sp low (r 15) (bias + coreRV64MemsetPLTBase) coreRV64MemsetPLT.size)
    (slot : Protected live sp low (r 15) (bias + coreRV64MemsetSlot) 8)
    (noCopy : r 13 &&& 1 = 0)
    (heap : UnlockPayloadHeap p live fn move response bias sp guard r m token.data.length) :
    ∃ s t u buf fresh ptr,
      Memset.Via p fn response [sp + 217, sp + 258]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s ∧
      Pushed p live response (bias + coreRV64EvalScriptBase) move sp buf fresh ptr token.data s t ∧
      (∀ flags checker, Script.eval flags .base checker 0 input.scriptSig.code.val [] =
        .ok [token.data]) ∧
      Memset.Via p fn response [sp + 345, sp + 386] t u ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 u ∧
      u.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12) ∧
      readLE u.mem (sp + 8) 8 = 0 ∧
      EmptyCopy u.mem sp ∧ Saved u.mem sp canary r ∧
      Output.Header u.mem (sp + 56) fresh (fresh + 24) (fresh + 24) ∧
      Output.Holds u.mem fresh ptr (ptr + word token.data.length) token.data ∧
      ∀ a k, Protected live sp low (r 15) a k → readLE u.mem a k = readLE m a k := by
  obtain ⟨s, t, buf, fresh, ptr, path, call, run, start⟩ :=
    unlock_payload sig parse pos bound loaded frames env runtime ready stack off minimal
      unlock space readable script text maximum copy lib heap
  obtain ⟨u, passed⟩ := passPayload copy (loaded.context frames) body stub slot runtime
    noCopy run start
  refine ⟨s, t, u, buf, fresh, ptr, path, call, run, ?_, passed⟩
  intro flags checker
  rw [sig]
  exact Spend.eval_payload flags checker parse (Spend.payloadLength parse bound) pos bound

end BtcLean.Impl.ISA.RV64.Verify
