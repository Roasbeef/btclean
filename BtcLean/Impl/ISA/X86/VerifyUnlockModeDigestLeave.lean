import BtcLean.Impl.ISA.X86.VerifyUnlockModeDigestWritten
import BtcLean.Impl.ISA.X86.VerifyUnlockAllResume

/-!
  # Returning the regular digest

  The caller's original saves, destination and return link remain
  outside both serialization and digest writes.

  Checked claims:
  * The guard, six pops and RET restore the original checker at +393.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash hiding inputCount
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {method : UInt8}

open BtcLean.Script.Sighash (anyoneCanPay isSingle isNone)
open Core.Legacy (inputCount inputSource selectedInput inputSource_selected inputSource_valid)
variable {work : Fin 5 → Memory} {x : TxIn}
variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}
open Core.Legacy (inputPrefix selectedInput_valid)

variable {choices : Nat → Fin 5 → Memory} {size : hash.length = 20} {finish : State}

variable {link : Word} {r fin done : State} {rows : Nat → Fin 4 → Memory}
  {one two lock tag : Memory} {replies : Fin 3 → Memory} {ready endRows message : State}

/-- The measured epilogue restores RAX to the result buffer,
all saved registers to their entry values and the caller's stack. -/
theorem ModeDigestWritten.leave
    (h : ModeDigestWritten method tx i coin hash signature s r replies)
    (decision : LegacyDecision tx i coin hash signature key ptr address array method v u t d)
    (before : SerializerFrame d.mem s.mem) :
    ∃ out, Restored permissions t r out ∧ out.mem = r.mem ∧
      out.pc = coreAMD64CheckECDSASignatureBase + 393 ∧
      out.regs 0 = digestBuffer ∧ out.regs 4 = checkerSP - 16 := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, reached⟩ := decision.entry.reached.path
  have top : t.regs 4 = hashSP + 792 := reached.call.stack.1
  have arg : t.regs 7 = digestBuffer := reached.call.buffers.1
  obtain ⟨bx, bp, s12, s13, s14, s15, savedLink⟩ := h.frame.saved decision before
  have link : readLE r.mem (hashSP + 792) 8 = readLE t.mem (t.regs 4) 8 := by
    rw [top, savedLink]
  have site := link.trans reached.call.stack.2.1
  obtain ⟨sp, _, _, tls, df⟩ := h.regs
  obtain ⟨last, out, path, ret, step, pc, mem, fs, rsp, ax, rb, rp, x, y, z, w, _⟩ :=
    Eval.LegacyHash.leave (f := r.flags) (fs := r.fsBase) h.source.text.1 h.source.text.2 sp
      (readable (by decide)) (by rw [tls]; exact readable (by decide))
      (by rw [tls]; exact h.source.guard) (by rw [site]; decide)
  rw [← h.pc] at path
  have result := ax.trans h.source.flags.2.2.2.1
  have dir := (CheckedTrace.direction (path.tail step)).trans df
  exact ⟨out, ⟨⟨last, out, path, ret, step, rfl⟩, pc.trans link, result.trans arg.symm,
    by rw [top, rsp]; rfl, ⟨rb.trans bx, rp.trans bp, x.trans s12, y.trans s13, z.trans s14,
      w.trans s15⟩, ⟨(fs.trans tls).trans reached.args.2.2.2.1.symm,
        dir.trans reached.args.2.2.2.2.symm⟩⟩, mem, pc.trans site, result, rsp⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
