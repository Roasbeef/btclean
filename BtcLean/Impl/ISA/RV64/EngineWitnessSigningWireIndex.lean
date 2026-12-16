import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireFill

/-!
  # The measured RV64 output index

  Checked claims:
  * The unsigned row field supplies all four writer bytes.
  * The interface and method remain the same across the intervening stores.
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

/-- The nil error from the transaction ID leads to the index
write through the same measured method, with the live outpoint slots. -/
theorem HashWritten.send (res : HashWritten baseMem tx i h sig method ptr n v) :
    ∃ u, CheckedTrace res.held.ctx.space.outputs.grant v u ∧
      WireWordCall wirePointSP (btcdRV64WriteOutPointBufBase + 156)
        res.held.item.prevout.vout u ∧
      PointLive baseMem tx i h sig method ptr n
        (SerializerInputs.bytes res.held.ctx.effective n ++ res.held.item.prevout.txid.val)
        u.mem := by
  have img := SigningSerial.pointMethod res.state.ready.linked
  have prior := CloneOutput.prior res.held.ctx.space
  obtain ⟨read, _, _, align⟩ := res.held.row
  obtain ⟨_, _, _, src, buf, cap⟩ := res.state.point
  obtain ⟨a, start, pc, top, thread, full, addr, parts, same⟩ :=
    wireIndexRead (p := res.held.ctx.space.outputs.grant) img.1 img.2.1
      ((readable (by decide)).mono prior.2.1) (by decide)
      (Spend.rvSlot read align (by decide) (by decide) (by decide)) res.caller.1
      res.result.2.1 cap src buf (res.held.ctx.indexed res.held.active).fields.2.1
  rw [← res.pc] at start
  have lanes : WireLanes wirePointSP (btcdRV64WriteOutPointBufBase + 124)
      res.held.item.prevout.vout a :=
    ⟨pc, top, thread.trans res.caller.2, full, addr, parts⟩
  obtain ⟨b, step, site, sp, g, room, arg, mem⟩ :=
    lanes.fill (prior := SerializerInputs.bytes res.held.ctx.effective n ++
      res.held.item.prevout.txid.val) (by rw [same]; exact res.state.ready) (by
      rw [same]
      exact wireIndexSite img.1 img.2.1 (separate (by decide) (by decide) (by decide)))
  rw [same] at mem
  have frame : Framed v.mem b.mem buffer 8 :=
    mem.symm ▸ wireWord_frame _ res.held.item.prevout.vout
  have live := res.state.buffered frame
  have code := SigningSerial.pointMethod live.ready.linked
  obtain ⟨u, trace, loc, link, stack, gor, obj, data, len, capacity, kept⟩ :=
    wireIndexCall code.1 code.2.1 (readable (by decide)) (by decide)
      ⟨by decide, readable (by decide)⟩ live.ready.table sp live.point.2.1
  change b.pc = btcdRV64WriteOutPointBufBase + 140 at site
  rw [← site] at trace
  refine ⟨u, start.trans ((step.mono prior).trans (trace.mono prior)),
    ⟨loc, link, ⟨stack, gor.trans g⟩, ⟨obj.trans live.point.2.2.1, data.trans arg,
      len, capacity.trans room⟩, ?_⟩, kept.symm ▸ live⟩
  rw [data, arg, len, kept, mem]
  exact SerializerWord.read32 (versionBytes_read _ _ _)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
