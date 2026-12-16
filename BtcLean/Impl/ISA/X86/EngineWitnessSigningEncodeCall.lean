import BtcLean.Impl.ISA.X86.EngineWitnessSigningEncodeStack

/-!
  # The call from the closure to BtcEncode

  Checked claims:
  * The saved table and digest pointers become the writer
    arguments. DX supplies the receiver and measured method.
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


/-- The active callback and driver keep the two interface words, both
callers, the hash receiver and the final result allocation above the encoder. -/
def CallbackSlots (m : Memory) : Prop :=
  readLE m (encodeSP + 64) 8 = driverSP + 104 ∧
  readLE m driverSP 8 = btcdAMD64DoubleHashRawBase + 165 ∧
  readLE m (encodeSP + 80) 8 = writerPtr ∧ readLE m (encodeSP + 88) 8 = hashPtr ∧
  readLE m (driverSP + 96) 8 = hashPtr ∧
  readLE m (driverSP + 104) 8 = signingSP + 240 ∧
  readLE m signingSP 8 = btcdAMD64CalcSignatureHashBase + 668 ∧
  readLE m (signingSP + 232) 8 = singlePtr

/-- The callback spills put the two live writer words next to the
linked return, below the retained driver slots. -/
theorem SigningCallback.upper (atCall : SigningCallback tx i hash sig method x e c) :
    CallbackSlots (callbackStack c.mem method) := by
  obtain ⟨_, _, bp, link, table, receiver⟩ := callbackStack_words c.mem method
  refine ⟨bp, link.trans atCall.links.1, table, receiver, ?_, ?_, ?_, ?_⟩
  all_goals rw [callbackStack_frame _ _ _ _ (separate (by decide) (by decide) (by decide))]
  exacts [atCall.driver, atCall.links.2.1, atCall.links.2.2, atCall.buffer]

/-- The call reaches the linked BtcEncode with the current message
and the same writer, protocol version zero and BaseEncoding. -/
structure EncodeCall (method : UInt8) (c y : State) : Prop where
  /-- The caller executes from the checked callback entry. -/
  trace : CheckedTrace (hashAccess permissions) c y
  /-- The entry is the linked transaction encoder. -/
  pc : y.pc = btcdAMD64TxEncodeBase
  /-- The active callback frame is above the encoder's return address. -/
  caller : y.regs 4 = encodeSP ∧ y.regs 5 = encodeSP + 64 ∧ y.regs 14 = 0x6000 ∧
    y.fsBase = c.fsBase ∧ y.regs 46 = 0 ∧ y.regs 47 = 0
  /-- The callback forwards its captured body and both writer words. -/
  args : y.regs 0 = signingSP + 72 ∧ y.regs 3 = writerPtr ∧ y.regs 1 = hashPtr ∧
    y.regs 7 = 0 ∧ y.regs 6 = 1
  /-- The five stores include the caller's actual method. -/
  mem : y.mem = callbackStack c.mem method
  /-- The earlier driver and callback retain all later return fields. -/
  upper : CallbackSlots y.mem

/-- The stack check uses the live guard. Three disjoint spills
preserve both captures before the actual call with the base mode. -/
theorem SigningCallback.encode (atCall : SigningCallback tx i hash sig method x e c)
    (addr : c.regs 2 = signingSP + 208) : ∃ y, EncodeCall method c y := by
  have img := SigningSerial.callback atCall.linked
  obtain ⟨sp, bp, thread, _, lo, hi⟩ := atCall.call.caller
  have access : UserSpan permissions.writable encodeSP 96 := writable (by decide) (by decide)
  have guard : UserSpan permissions.readable (c.regs 14 + 16) 8 := by
    rw [thread]
    exact readable (by decide)
  have room : (readLE c.mem (c.regs 14 + 16) 8).toNat < (encodeSP + 72).toNat := by
    rw [thread, atCall.guard]
    decide
  obtain ⟨_, d, first, pos, top, base, gor, fs, l, h, table, obj, dx, mem⟩ :=
    encodeSave (f := c.flags) (fs := c.fsBase) img.1 img.2.1 access guard room sp
  rw [← atCall.call.pc] at first
  rw [bp, atCall.call.args.1, atCall.call.args.2] at mem
  change d.mem = callbackSpills c.mem at mem
  have kept : Btcd.RiscV.Text.Mapped btcdAMD64CalcSignatureHashFuncBase
      btcdAMD64CalcSignatureHashFunc d.mem := by
    rw [mem]
    exact (callbackSpills_frame _).mapped (missesText access img.2.1) img.1
  have read : UserSpan permissions.readable (d.regs 2) 20 := by
    rw [dx, addr]
    exact readable (by decide)
  obtain ⟨_, y, second, pc, stack, link, g, segment, low, high, tx, bx, cx, di, si, out⟩ :=
    encodeCall (f := d.flags) (fs := d.fsBase) kept img.2.1 access read top
  rw [← pos] at second
  obtain ⟨_, body, tag⟩ := atCall.capture
  rw [addr] at body tag
  rw [dx, addr, mem, callbackSpills_frame _ _ _ (separate (by decide) (by decide) (by decide)),
    body] at tx
  rw [dx, addr, mem, callbackSpills_frame _ _ _ (separate (by decide) (by decide) (by decide)),
    tag] at out
  exact ⟨y, hashAccess_trace (first.trans second), pc,
    ⟨stack, link.trans base, g.trans (gor.trans thread), segment.trans fs,
      low.trans (l.trans lo), high.trans (h.trans hi)⟩,
    ⟨tx, bx.trans (table.trans atCall.call.args.1),
      cx.trans (obj.trans atCall.call.args.2), di, si⟩, out, out.symm ▸ atCall.upper⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
