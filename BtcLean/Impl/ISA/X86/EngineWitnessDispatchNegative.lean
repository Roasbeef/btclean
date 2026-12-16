import BtcLean.Impl.ISA.X86.ExecuteDispatchReload
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchHandler
import BtcLean.Impl.ISA.X86.EngineWitnessSigRejected

/-!
  # The failed ECDSA equation at CHECKSIG

  Checked claims:
  * A false verified result reaches the nil slice decision.
  * The three returns preserve the original constructor and final cursor.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.RV64.EngineWitness (low)
variable {o j l z result out dest : State} {link : Word} {bytes : List UInt8}


open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

/-- A false result reloads the measured engine and full signature
length. With the original policy flags the handler places the nil slice. -/
theorem DispatchHandler.empty (entered : DispatchHandler a t signature)
    (no : t.regs 0 = 0) (code : CheckSigCode a.mem) (env : Setup permissions live old a.mem) :
    ∃ out, SigPlaced t out := by
  have orig := entered.origin
  have image := code.handler.after orig.higher.kept
  have run := dispatchReload (r := t.regs) (f := t.flags) (fs := t.fsBase)
    image.1 image.2.1 (by rw [entered.top]; exact readable (by decide))
    (by rw [entered.top]; exact readable (by decide)) no
  rw [← entered.pc] at run
  obtain ⟨valid, u, path, pc, top, _, thread, fs, lo, hi, bit, _, recv, mem⟩ := run
  have decision := sigFalse (m := u.mem) (r := u.regs) (f := u.flags) (fs := u.fsBase)
    (vm := window 0) (by rw [mem]; exact image.1) image.2.1 (readable (by decide))
    (by rw [recv, entered.top, entered.engine]) (by rw [bit]; decide)
    (by rw [mem]; exact orig.policy.1) (by rw [mem]; exact orig.policy.2)
  rw [← pc] at decision
  obtain ⟨_, b, tail, dest, sp, _, tg, tls, l, h, engine, zero, nil, same⟩ := decision
  exact orig.place (addr := 0) (width := 0) code env
    ⟨valid, b, path.trans tail, dest, sp.trans (top.trans entered.top),
      tg.trans (thread.trans entered.thread), tls.trans fs, l.trans lo, h.trans hi,
      engine, zero, nil, same.trans mem⟩

/-- The real checked nil item on a failed equation rejoins the same
terminal state as a parser rejection, with its own completed path. -/
theorem DispatchHandler.negative (entered : DispatchHandler a t signature)
    (no : t.regs 0 = 0) (code : CheckSigCode a.mem)
    (call : CheckSigCall m sig hash signature key z a) (fixed : FromConstructor m i sig hash a.mem)
    (ok : Segment.Installed m (DigestLayout.parts i n sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) : ∃ f last, SigStep m i sig hash a t f last := by
  obtain ⟨_, _, _, _, _, _, entry⟩ := call.1
  have orig := entered.origin
  obtain ⟨u, placed⟩ := entered.empty no code ((DigestLayout.setupIn ok).after entry.kept)
  obtain ⟨f, stored⟩ := SigPlacedAt.exit (addr := 0) (width := 0) placed entered.link orig code
  obtain ⟨last, leave⟩ := stored.leave orig call (DigestLayout.dispatchCodeIn ok)
  have after := (stored.higher orig).controls call size fixed
  refine ⟨f, last, orig, stored, leave, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [leave.memory]
  · exact stored.kept orig call
  · exact after.fixed
  · exact after.context
  · exact stored.fields orig
  · exact after.endAt
  exact after.count

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
