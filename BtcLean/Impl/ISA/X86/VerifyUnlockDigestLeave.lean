import BtcLean.Impl.ISA.X86.EvalLegacyRestore
import BtcLean.Impl.ISA.X86.VerifyUnlockDigestWritten

/-!
  # The checked ordinary SignatureHash epilogue

    The call link and six saved registers sit between the SHA receiver
  and the result. The complete serializer, both SHA passes and the
  nested reset leave this interval untouched.

  Checked claims:
  * All six saved words and the original caller link survive the complete writer path.
  * The measured guard and RET return the original result pointer and restore the ABI.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

variable {size : hash.length = 20}

variable {link : Word} {r fin done : State} {rows : Nat → Fin 4 → Memory}
  {tag script lock method : Memory}

variable {replies : Fin 3 → Memory}

/-- The six saved register words and the return address come from
the original hash entry, before serialization started. -/
theorem DigestWrites.saved {method : UInt8}
    (h : DigestWrites s.mem r.mem)
    (decision : LegacyDecision tx i coin hash signature key ptr address array method v u t d)
    (before : SerializerFrame d.mem s.mem) :
    readLE r.mem (hashSP + 744) 8 = t.regs 3 ∧ readLE r.mem (hashSP + 752) 8 = t.regs 5 ∧
      readLE r.mem (hashSP + 760) 8 = t.regs 12 ∧ readLE r.mem (hashSP + 768) 8 = t.regs 13 ∧
      readLE r.mem (hashSP + 776) 8 = t.regs 14 ∧ readLE r.mem (hashSP + 784) 8 = t.regs 15 ∧
      readLE r.mem (hashSP + 792) 8 = readLE t.mem (hashSP + 792) 8 := by
  have a : DisjointRead (scratchAt (countLink true)) 4944 (hashSP + 744) 56 :=
    separate (by decide) (by decide) (by decide)
  have b : DisjointRead (scratchAt writerLink) 4104 (hashSP + 744) 56 :=
    separate (by decide) (by decide) (by decide)
  have c : DisjointRead writerContext 104 (hashSP + 744) 56 :=
    separate (by decide) (by decide) (by decide)
  have e : DisjointRead digestBuffer 32 (hashSP + 744) 56 :=
    separate (by decide) (by decide) (by decide)
  have same (j : Nat) (bound : j + 8 ≤ 56) :=
    (h _ _ (b.field j 8 bound) (c.field j 8 bound) (e.field j 8 bound)).trans
      (before _ _ (a.field j 8 bound))
  obtain ⟨bx, bp, s12, s13, s14, s15⟩ := decision.choice.saves
  exact ⟨(same 0 (by decide)).trans bx, (same 8 (by decide)).trans bp,
    (same 16 (by decide)).trans s12, (same 24 (by decide)).trans s13,
    (same 32 (by decide)).trans s14, (same 40 (by decide)).trans s15,
    (same 48 (by decide)).trans (decision.choice.frame _ _
      (separate (by decide) (by decide) (by decide)))⟩

/-- The method-one result retains the original saved registers and return word. -/
theorem DigestWritten.saved
    (h : DigestWritten tx i coin hash signature s r replies)
    (decision : LegacyDecision tx i coin hash signature key ptr address array 1 v u t d)
    (before : SerializerFrame d.mem s.mem) :
    readLE r.mem (hashSP + 744) 8 = t.regs 3 ∧ readLE r.mem (hashSP + 752) 8 = t.regs 5 ∧
      readLE r.mem (hashSP + 760) 8 = t.regs 12 ∧ readLE r.mem (hashSP + 768) 8 = t.regs 13 ∧
      readLE r.mem (hashSP + 776) 8 = t.regs 14 ∧ readLE r.mem (hashSP + 784) 8 = t.regs 15 ∧
      readLE r.mem (hashSP + 792) 8 = readLE t.mem (hashSP + 792) 8 :=
  h.frame.saved decision before

/-- The actual guard test, pops and RET at +1107 restore the entry
ABI and return to the original signature checker with RAX pointing
at the buffer now holding the digest. -/
theorem DigestWritten.leave
    (h : DigestWritten tx i coin hash signature s r replies)
    (decision : LegacyDecision tx i coin hash signature key ptr address array 1 v u t d)
    (before : SerializerFrame d.mem s.mem) :
    ∃ out, Restored permissions t r out ∧ out.mem = r.mem ∧
      out.pc = coreAMD64CheckECDSASignatureBase + 393 ∧
      out.regs 0 = digestBuffer ∧ out.regs 4 = checkerSP - 16 := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, reached⟩ := decision.entry.reached.path
  have top : t.regs 4 = hashSP + 792 := reached.call.stack.1
  have arg : t.regs 7 = digestBuffer := reached.call.buffers.1
  obtain ⟨bx, bp, s12, s13, s14, s15, savedLink⟩ := h.saved decision before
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
