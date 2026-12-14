import BtcLean.Impl.ISA.RV64.VerifyFinishNumber
import BtcLean.Impl.ISA.Spend.NumericEmpty

/-!
  # The RV64 legacy verdict for a number supplied by scriptSig

  This path carries an allocated item across both interpreter calls.
  The second evaluation has an empty script, so the caller tests
  the number supplied by the input and releases both allocations.

  Checked claims:
  * For an ordered coin list and selected input with both template
    rules off, the linked verifier returns the independent verdict.
  * The four fills, two allocations and two releases are visible
    in order. The caller's protected bytes and saved registers
    survive the return.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Success Both)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp low guard fn canary data stop : Word} {count n : Nat} {op : UInt8}
  {live remaining : Word → Prop} {response : State → Option State}

/-- With P2SH, WITNESS, SIGPUSHONLY and CLEANSTACK off,
a positive integer after a legal OP_NOP prefix in scriptSig and
an empty scriptPubKey produce the selected input's Script verdict
at the original verifier return, with status zero when requested. -/
theorem returns_numericEmpty {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (pk : coin.output.scriptPubKey.code.val = [])
    (legacy : flags.p2sh = false) (disabled : flags.witness = false)
    (bit : r 13 &&& 1 = if flags.p2sh then 1 else 0)
    (flag : r 13 &&& 2048 = if flags.witness then 2048 else 0)
    (clean : r 13 &&& 256 = 0) (link : r 1 &&& ~~~1 = r 1)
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
    (empty : EmptyScript p m sp (r 15) (r 11))
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (h : Legacy p live remaining m bias sp low guard r)
    (heap : UnlockHeap p live fn response bias sp low guard r m)
    (release : ReleaseInput p live remaining fn response bias sp low r m) :
    let ok := BtcLean.Script.scriptCheck flags coins i tx
    ∃ s t u v buf fresh,
      Memset.Via p fn response [sp + 217, sp + 258]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s ∧
      Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t ∧
      Success p live s.regs s.mem low (child sp) n buf fresh t ∧
      (∀ flags checker, Script.eval flags .base checker 0 input.scriptSig.code.val [] =
        .ok [Script.ScriptNum.encode n]) ∧
      Memset.Via p fn response [sp + 345, sp + 386] t u ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 u ∧
      CheckedTrace p u v ∧
      ThroughCleanup p remaining response (bias + coreRV64VerifyScriptBase) sp fresh buf 1 v
        (Returned r remaining m sp low ok 0) := by
  rw [Spend.scriptCheck_numericEmpty flags ordered selected spent sig pk limit pos bound opcode
    disabled]
  rw [legacy] at bit
  rw [disabled] at flag
  obtain ⟨body, stub⟩ := h.prefix (loaded.context frames) num.number.write
  obtain ⟨s, t, u, buf, fresh, path, first, run, done, agreement, fills, call, _,
      noCopy, copy, saved, header, holds, keep⟩ :=
    reachPkNumeric sig limit pos bound opcode loaded frames env runtime ready stack off
      unlock apart readable read (h.frame.mono h.subset) num body stub h.slot bit heap
  have ⟨_, _, _, byte, item, _⟩ := done
  obtain ⟨v, trace, result⟩ :=
    finishNumericEmpty pos bound loaded frames env stack link flag clean empty num h
      call noCopy copy saved byte item header holds keep
      (fun start => release s t u start buf fresh path run byte item fills)
  exact ⟨s, t, u, v, buf, fresh, path, first, run, done, agreement, fills, call, trace, result⟩

end BtcLean.Impl.ISA.RV64.Verify
