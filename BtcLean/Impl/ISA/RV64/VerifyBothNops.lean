import BtcLean.Impl.ISA.RV64.VerifyNopSpend
import BtcLean.Impl.ISA.RV64.VerifyReaderInputs

/-!
  # Independent OP_NOP counts in both linked RV64 interpreter calls

  The unlocking script uses the reader before the locking script
  starts. Its private frame may be overwritten. The second call
  recovers the original inputs using read and write permissions
  and the private frames of the numeric helpers.

  Checked claims:
  * The operation limit applies independently in both scripts.
  * After a positive final constant the verifier returns the
    selected verdict and optional status zero or 42 through
    allocation, template checks and cleanup.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Allocations Success Both)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp low guard fn canary data stop : Word} {n : Nat} {op : UInt8}
  {live remaining : Word → Prop} {response : State → Option State}

/-- A nonempty legal OP_NOP scriptSig followed by up to 201 OP_NOPs
and a positive small integer returns the selected input's Script
verdict, with the caller's registers and protected bytes restored. -/
theorem returns_bothNops {first count : Nat} {sigData sigStop : Word}
    {flags : BtcLean.Script.Flags} {coins : List Coin}
    {tx : Tx} {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = List.replicate (first + 1) 97)
    (pk : coin.output.scriptPubKey.code.val = List.replicate count 97 ++ [op])
    (limit : count ≤ 201)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1) (off : r 13 &&& 32 = 0)
    (unlock : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 10)
      sigData sigStop (List.replicate (first + 1) 97))
    (legal : first < 201) (bytes : Span p.readable sigData (first + 1))
    (apart : DisjointRead (child sp + -112) 112 (r 10) 32)
    (slot : DisjointRead (child sp + -112) 112 (bias + coreRV64MemsetSlot) 8)
    (statics : StaticSafe (bias + coreRV64EvalScriptBase) sp)
    (constants : CountData p m (bias + coreRV64EvalScriptBase) sp (r 15))
    (reach : DisjointRead low 144 (r 11) 32)
    (keep : DisjointRead low 144 data (count + 1))
    (readable : Span p.readable data (count + 1))
    (object : Span live (r 11) 32) (script : Span live data (count + 1))
    (read : DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4)
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop (List.replicate count 97 ++ [op]))
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (suffix : Suffix p live remaining m bias sp low guard r flags (tx.inputWitness i))
    (heap : PositiveHeap p live remaining fn response bias sp low guard r m) :
    let ok := BtcLean.Script.scriptCheck flags coins i tx
    ∃ s t u buf fresh,
      Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t ∧
      Success p live s.regs s.mem low (child sp) n buf fresh t ∧
      CheckedTrace p t u ∧
      ThroughCleanup p remaining response (bias + coreRV64VerifyScriptBase) sp fresh buf 1 u
        (Returned r remaining m sp low ok (finalCode ok)) := by
  rw [Spend.scriptCheck_bothNops flags ordered selected spent sig pk legal limit pos bound opcode]
  obtain ⟨s, path, call, ptr, bit, headers, saved, _, _, kept⟩ :=
    reachPkNops loaded frames env runtime ready stack off unlock legal bytes
      apart slot statics constants
  obtain ⟨prior, scratch, preserved⟩ := splitReader kept
  have top : child sp = low + 144 := num.number.stack
  have image := loaded.reader unlock.reader.write slot scratch
  have base := env.reader unlock.reader statics scratch
  have dest : DisjointRead (child sp + -112) 112 (r 11) 32 := by
    rw [top, BitVec.add_assoc]
    exact reach.storeField 32 112 (by decide)
  have pk' := locking.readerFrame dest scratch
  have resume := suffix.reader top unlock.reader.write scratch
  have intact : Intact r sp canary prior s.mem := ⟨preserved, headers, saved⟩
  obtain ⟨alloc, release⟩ := heap s path call
  have result := fromNopPk limit pos bound opcode image frames base stack link pk' reach
    keep readable object script read (num.reader scratch) resume call ptr bit intact alloc release
  exact result.returnedProtected path call
    (fun a k safe => kept a k safe.2.2 (safe.reader top)) suffix.subset

end BtcLean.Impl.ISA.RV64.Verify
