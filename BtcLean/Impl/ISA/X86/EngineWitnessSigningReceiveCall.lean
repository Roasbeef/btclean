import BtcLean.Impl.ISA.X86.EngineWitnessSigningReceiveStack

/-!
  # The serializer calls the linked receive

  Checked claims:
  * The encoder loads the channel before clearing its destination.
    The actual call retains the same BX through the +120 link.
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

/-- The receive uses the original initialized pool and the cleared
local header in this encoder frame. -/
structure ReceiveCall (y k : State) : Prop where
  /-- The prologue, argument saves, clears and call are checked together. -/
  trace : CheckedTrace (hashAccess permissions) y k
  /-- The caller enters the nonblocking helper. -/
  pc : k.pc = btcdAMD64SelectRecvBase
  /-- The saved return word and caller state use the reached stack. -/
  caller : k.regs 4 = serializerSP - 8 ∧ k.regs 5 = serializerSP + 152 ∧
    k.regs 14 = 0x6000 ∧ k.fsBase = y.fsBase ∧ k.regs 46 = 0 ∧ k.regs 47 = 0
  /-- The destination is the local slice. -/
  dst : k.regs 0 = serializerSP + 120
  /-- The channel handle comes from the loaded global. -/
  arg : k.regs 3 = readLE y.mem btcdAMD64BinarySerializer 8
  /-- Memory records all stores and the +120 continuation. -/
  mem : k.mem = receiveStack y.mem

/-- The loaded encoder reaches the receive call with the actual pool
word in BX and the address of its local slice in AX. -/
theorem SigningEncoder.request (enc : SigningEncoder tx i hash sig method x c y) :
    ∃ k, ReceiveCall y k := by
  have img := SigningSerial.encoder enc.linked
  obtain ⟨sp, bp, thread, _, lo, hi⟩ := enc.call.caller
  obtain ⟨tx, bx, cx, di, si⟩ := enc.call.args
  have write : UserSpan permissions.writable serializerSP 200 := writable (by decide) (by decide)
  have push : UserSpan permissions.writable (serializerSP - 8) 8 :=
    writable (by decide) (by decide)
  have guard : UserSpan permissions.readable (y.regs 14 + 16) 8 := by
    rw [thread]
    exact readable (by decide)
  have room : (readLE y.mem (y.regs 14 + 16) 8).toNat < (serializerSP + 128).toNat := by
    rw [thread, enc.guard]
    decide
  have safe := missesText write img.2.1
  obtain ⟨_, a, beginPath, pos, top, base, gor, fs, l, h, body, table, obj, proto, mode, mem⟩ :=
    serializerStart (f := y.flags) (fs := y.fsBase) img.1 img.2.1 write guard room sp lo
  rw [← enc.call.pc] at beginPath
  rw [bp] at mem
  have code := (serializerStart_frame y.mem).mapped safe img.1
  rw [← mem] at code
  obtain ⟨_, b, save, site, regs, seg, out⟩ := serializerSave (f := a.flags) (fs := a.fsBase)
    code img.2.1 write top (proto.trans di) (mode.trans si)
  rw [← pos] at save
  rw [mem, body, tx, table, bx, obj, cx] at out
  change b.mem = serializerSaved y.mem at out
  have saved := (serializerSaved_frame y.mem).mapped safe img.1
  rw [← out] at saved
  obtain ⟨_, d, clear, atLoad, same, segment, ready⟩ :=
    serializerClear (f := b.flags) (fs := b.fsBase) saved img.2.1 write
      (regs ▸ top) (regs ▸ l) (regs ▸ h.trans hi)
  rw [← site] at clear
  rw [out] at ready
  change d.mem = serializerReady y.mem at ready
  have loaded := (serializerReady_frame y.mem).mapped safe img.1
  rw [← ready] at loaded
  rw [regs] at same
  obtain ⟨_, k, invoke, atCall, stack, link, reg, rest, low, high, dst, chan, result⟩ :=
    serializerReceive (f := d.flags) (fs := d.fsBase) loaded img.2.1 write push
      (readable (by decide)) (same ▸ top) (same ▸ l) (same ▸ h.trans hi)
  rw [← atLoad] at invoke
  rw [same] at link reg low high
  rw [ready] at result chan
  rw [serializerReady_frame _ _ _ (separate (by decide) (by decide) (by decide))] at chan
  exact ⟨k, hashAccess_trace (((beginPath.trans save).trans clear).trans invoke), atCall,
    ⟨stack, link.trans base, reg.trans (gor.trans thread),
      rest.trans (segment.trans (seg.trans fs)), low.trans l, high.trans (h.trans hi)⟩,
    dst, chan, result⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
