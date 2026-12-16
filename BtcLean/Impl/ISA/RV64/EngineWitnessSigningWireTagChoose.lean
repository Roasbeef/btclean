import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagActive

/-!
  # The second linked UInt32 test

  Checked claims:
  * The actual hash comparisons preserve the argument registers.
  * Both pointer and hash agree at the checked method load.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The pinned argument read selects the same UInt32 candidate
and the original pointer selects the measured method dispatch. -/
theorem FastLive.choose (now : FastLive baseMem method prior t.mem)
    (pc : t.pc = btcdRV64BinaryFastBase + 82) (args : FastArgs t.regs) :
    ∃ u, CheckedTrace permissions t u ∧ u.pc = btcdRV64BinaryFastBase + 1266 ∧
      u.regs 2 = t.regs 2 ∧ u.regs 27 = t.regs 27 ∧ u.regs 10 = tagPtr ∧
      u.regs 11 = 4 ∧ u.regs 12 = 4 ∧ u.regs 13 = btcdRV64LittleEndianITabBase ∧
      u.regs 14 = btcdRV64ZeroBase ∧ u.regs 16 = encoderSP + 60 ∧ u.mem = t.mem := by
  have code := now.held.ready.pool.binaryFast
  obtain ⟨p, n, c, table, obj, typ, source⟩ := args
  obtain ⟨a, first, addr, hash, sp, g, ptr, len, cap, order, receiver, descr, value, mem⟩ :=
    wireTagSelect code.1 code.2.1 typ ⟨by decide, readable (by decide)⟩
      now.held.ready.pool.uint32Hash
  rw [← pc] at first
  have image := mem.symm ▸ code
  obtain ⟨b, range, loc, h, top, gor, buf, size, room, tab, recv, ty, val, eq⟩ :=
    wireTagRange image.1 image.2.1 hash
  rw [← addr] at range
  have restored := eq.trans mem
  have last := restored.symm ▸ code
  obtain ⟨u, check, pos, base, thread, x, y, z, itab, rcvr, src, unchanged⟩ :=
    wireTagPointer last.1 last.2.1 (ty.trans (descr.trans typ)) h
  rw [← loc] at check
  exact ⟨u, first.trans (range.trans check), pos, base.trans (top.trans sp),
    thread.trans (gor.trans g), x.trans (buf.trans (ptr.trans p)),
    y.trans (size.trans (len.trans n)), z.trans (room.trans (cap.trans c)),
    itab.trans (tab.trans (order.trans table)), rcvr.trans (recv.trans (receiver.trans obj)),
    src.trans (val.trans (value.trans source)), unchanged.trans restored⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
