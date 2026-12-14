import BtcLean.Impl.ISA.X86.VerifyZeroSpend
import BtcLean.Impl.ISA.X86.EvalNopReturn

/-!
  # Up to 201 OP_NOPs following OP_0 in x86-64 VerifyScript

  The locking call reads the same prevector again after allocating
  the empty element. Keep the script and linked dispatch table live
  through the allocation, then use the singleton cleanup path.

  Checked claims:
  * The verifier prefix and first allocation preserve the data for
    each checked iteration of the linked interpreter.
  * With SIGPUSHONLY and MINIMALDATA off, the linked entry rejects
    this spend with one allocation and one release, in agreement
    with scriptCheck for the selected input and coin.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open Eval.Copy (Resources Via Success)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary ret data stop fresh : Word} {s t : State}
  {live remaining : Word → Prop} {response : State → Option State}

variable {n : Nat}

/-- Repeated OP_NOPs need the original reader, storage, script and
dispatch table through the initial stack allocation. -/
structure ZeroNopInputs (p : Permissions) (live : Word → Prop) (m : Memory)
    (base sp low err obj data : Word) (len : Nat) : Prop where
  /-- The reader survives the allocation. -/
  reader : Span live (base + 0xd3b0) coreAMD64GetOp.size
  /-- The script object remains live outside the helper frames. -/
  object : Span live obj 32 ∧ DisjointRead low 136 obj 32
  /-- The inline or external bytes survive the allocation. -/
  script : Span live data len ∧ DisjointRead low 136 data len
  /-- The interpreter can read every script byte. -/
  bytes : UserSpan p.readable data len
  /-- The linked table has the interpreter's load bias. -/
  table : Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch m
  /-- Entry 18 is readable. -/
  read : UserSpan p.readable (base + 1094 + 0x45e312#64 + 72#64) 4
  /-- The table remains live outside the allocation helper frames. -/
  alive : Span live (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch.size ∧
    DisjointRead low 136 (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch.size
  /-- The two interpreter calls and any status writes miss the table. -/
  safe : Outside sp err (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch.size

/-- The verifier prefix supplies the reader, represented script and
dispatch table to the shared singleton loop at the locking call. -/
theorem ZeroNopInputs.forCall {bytes : List UInt8}
    (h : ZeroNopInputs p live m (bias + coreAMD64EvalScriptBase) sp low (r 9) (r 6) data
      bytes.length)
    (locking : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop bytes)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r m t) :
    Eval.Copy.NopInputs p live t.mem t.regs (bias + coreAMD64EvalScriptBase) low sp (r 9)
      data bytes.length := by
  obtain ⟨⟨_, _, _, _, _, dst, obj, _, _, _, output, _⟩, keep, _⟩ := start
  refine ⟨h.reader, ?_, ?_, h.bytes, keep.mapped h.safe h.table, h.read, ?_, ?_⟩
  · rw [dst, obj]
    exact ⟨h.object.1, h.object.2, locking.object.1.storeField 1984 24 (by decide)⟩
  · rw [dst]
    exact ⟨h.script.1, h.script.2, locking.script.1.storeField 1984 24 (by decide)⟩
  · rw [dst]
    exact ⟨h.alive.1, h.alive.2, h.safe.1.storeField 1984 24 (by decide)⟩
  · unfold Eval.Numeric.SeparateData
    rw [output]
    exact ⟨stackPrefix h.safe.1 (by decide), outside_outputs h.safe (.inr rfl)⟩

/-- The second interpreter call consumes OP_0 and the full OP_NOP
suffix, returning one empty stack element to the verifier. -/
theorem Zero.evaluateNops (bound : n ≤ 201)
    (h : Zero p live remaining s.mem bias sp low fs canary r)
    (ctx : Context p s.mem bias sp fs (r 9) canary)
    (minimal : (r 1).truncate 32 &&& 64 = 0)
    (locking : Locking p s.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop
      (0 :: List.replicate n 97))
    (inputs : ZeroNopInputs p live s.mem (bias + coreAMD64EvalScriptBase) sp low (r 9) (r 6)
      data (0 :: List.replicate n 97 : List UInt8).length)
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t)
    (alloc : StackCopy.Runtime p live response (bias + coreAMD64EvalScriptBase + 1094 + -0x677e6)
      (low + 16) t) :
    ∃ u fresh, Via p live response (bias + coreAMD64EvalScriptBase + 1094) low fresh t u ∧
      Success p live t.regs t.mem low sp fs (r 9) (bias + coreAMD64VerifyScriptBase + 523)
        fresh u := by
  obtain ⟨prog, off, reserved, copy, empty, separate, runtime, entry⟩ :=
    h.arguments ctx minimal locking path start alloc
  have result := Eval.Copy.returns_zeroNops bound prog off reserved copy empty separate
    (inputs.forCall locking start) runtime
  rw [entry] at result
  obtain ⟨before, u, ptr, via, _, step, done⟩ := result
  exact ⟨u, ptr, via.append (.tail .refl step), done⟩

/-- Given empty scriptSig and OP_0 followed by up to 201 OP_NOPs
in the selected coin, VerifyScript returns false and, when requested,
code two. Its verdict agrees with scriptCheck for any witness. -/
theorem returns_zeroNops {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat} (bound : n ≤ 201)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = 0 :: List.replicate n 97)
    (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (link : Link p m sp (r 9) ret) (off : r 1 &&& 32 = 0)
    (minimal : (r 1).truncate 32 &&& 64 = 0)
    (unlock : EmptyScript p m sp (r 9) (r 7))
    (locking : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop
      (0 :: List.replicate n 97))
    (inputs : ZeroNopInputs p live m (bias + coreAMD64EvalScriptBase) sp low (r 9) (r 6)
      data (0 :: List.replicate n 97 : List UInt8).length)
    (zero : Zero p live remaining m bias sp low fs canary r)
    (heap : ZeroHeap p live remaining response bias sp low fs r f m) :
    ZeroResult p live remaining response bias sp low fs ret r f m
      (BtcLean.Script.scriptCheck flags coins i tx) := by
  rw [Spend.scriptCheck_zeroNops flags bound ordered selected spent sig pk]
  obtain ⟨_, s, path, start⟩ := reachPk (f := f) ctx warm stack off unlock
  have alloc := (heap s path start.1).1
  obtain ⟨t, fresh, via, done⟩ :=
    zero.evaluateNops bound (s := ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩)
      ctx minimal locking inputs path start alloc
  exact zero.finish ctx stack link heap path start via done

end BtcLean.Impl.ISA.X86.Verify
