import BtcLean.Impl.ISA.X86.VerifyReturn
import BtcLean.Impl.ISA.Spend.Empty

/-!
  # The x86-64 VerifyScript verdict on two empty scripts

  Each interpreter call succeeds. The final stack remains empty,
  so the verifier rejects the input regardless of witness contents.
  The initialized path uses only checked linked instructions.

  Checked claims:
  * The verifier returns false and reports error two if requested.
  * This verdict agrees with scriptCheck on every represented input
    with empty input and spent output scripts.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp fs canary ret : Word}

/-- The linked verifier image supplies all 873 bytes used by the
prefix proof, with the same permissions and separation from the stack. -/
theorem loaded (text : Mapped base coreAMD64VerifyScript m)
    (exec : UserSpan p.executable base coreAMD64VerifyScript.size)
    (safe : DisjointRead sp 2632 base coreAMD64VerifyScript.size) :
    Mapped base part m ∧ UserSpan p.executable base part.size ∧
      DisjointRead sp 2632 base part.size := by
  have fits : 0 + 873 ≤ coreAMD64VerifyScript.size := by decide +kernel
  have image := region_mapped text 0 873
  have fetch := region_span exec fits
  have apart := region_apart safe fits
  rw [BitVec.add_zero, ← part_eq] at image fetch apart
  exact ⟨image, fetch, apart⟩

/-- The static empty witness has already been initialized. -/
def WitnessReady (p : Permissions) (m : Memory) (bias sp : Word) : Prop :=
  UserSpan p.readable (bias + coreAMD64WitnessGuard) 1 ∧
  (readLE m (bias + coreAMD64WitnessGuard) 1).truncate 8 ≠ 0 ∧
  DisjointRead sp 2632 (bias + coreAMD64WitnessGuard) 1

/-- With SIGPUSHONLY off and initialized statics, the linked verifier
rejects two empty scripts with either P2SH setting. Both interpreter
calls retire their returns before the verifier restores its caller. -/
theorem rejects_empty (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (link : Link p m sp (r 9) ret) (off : r 1 &&& 32 = 0)
    (sig : EmptyScript p m sp (r 9) (r 7)) (pk : EmptyScript p m sp (r 9) (r 6)) :
    Returns p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ (Rejected r m sp fs ret) := by
  unfold WitnessReady at warm
  rw [← (locations bias).1] at warm
  obtain ⟨guard, set, sep⟩ := warm
  obtain ⟨_, t, path, pc, live, same, frame, saved, inputs, _⟩ :=
    enter (f := f) ctx.text ctx.safe ctx.read ctx.write stack ctx.tls ctx.away.1
      ctx.value guard set sep ctx.status off ctx.exec
  obtain ⟨_, u, run, dest, seg, top, bp, err, one, changes, fields⟩ :=
    both (ctx.after path frame) pc same live saved inputs (sig.after frame) (pk.after frame)
  have total := frame.trans changes
  have back : Back (bias + coreAMD64VerifyScriptBase) sp fs canary r m 523 u :=
    ⟨dest, seg, top, bp, err, one, total, fields⟩
  have bothCalls := path.trans run
  exact Returns.prepend bothCalls
    (finish (ctx.after bothCalls total) stack (link.after total) back)

open BtcLean.Script in
/-- On a selected input with both scripts empty, the x86-64 verifier
returns the scriptCheck verdict for any witness and consensus flags.
The checked trace needs no external transition. -/
theorem returns_empty {flags : BtcLean.Script.Flags} {coins : List Coin}
    {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sigEmpty : input.scriptSig.code.val = []) (pkEmpty : coin.output.scriptPubKey.code.val = [])
    (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (link : Link p m sp (r 9) ret) (off : r 1 &&& 32 = 0)
    (sig : EmptyScript p m sp (r 9) (r 7)) (pk : EmptyScript p m sp (r 9) (r 6)) :
    Returns p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩
      (fun t => Rejected r m sp fs ret t ∧ (t.regs 0 != 0) = scriptCheck flags coins i tx) := by
  obtain ⟨before, t, path, tail, step, rejected⟩ :=
    rejects_empty (f := f) ctx warm stack link off sig pk
  refine ⟨before, t, path, tail, step, rejected, ?_⟩
  rw [rejected.2.2.2.1, Spend.scriptCheck_empty flags ordered selected spent sigEmpty pkEmpty]
  rfl

end BtcLean.Impl.ISA.X86.Verify
