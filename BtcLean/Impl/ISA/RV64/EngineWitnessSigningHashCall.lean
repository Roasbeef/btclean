import BtcLean.Impl.ISA.RV64.EngineWitnessSigningHashStack

/-!
  # Reaching the RV64 hash record allocator

  Checked claims:
  * The checked prologue and clear lead to a typed runtime request
    with the installed descriptors, original links and active guard.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {k : State}

/-- The driver's nested newobject call uses the installed 120-byte record. -/
structure HashRequest (x k : State) : Prop where
  /-- The checked steps start at the same reached driver entry. -/
  trace : CheckedTrace permissions x k
  /-- The allocation uses the concrete digest type and +94 link. -/
  call : ObjectCall permissions driverSP 0x6000 (btcdRV64DoubleHashRawBase + 94)
    btcdRV64ShaDigestTypeBase btcdRV64ShaDigestType 120 k
  /-- Only the two saved words and the cleared result change. -/
  mem : k.mem = driverStack x.mem
  /-- All driver methods, descriptors and the cache remain available. -/
  methods : DriverImages k.mem
  /-- The goroutine retains its original stack guard. -/
  guard : readLE k.mem (0x6000 + 16) 8 = 0x7000

/-- The typed call uses the same live program and nested allocation
trampoline throughout the guard and every zero store. -/
theorem SigningWriter.request (writer : SigningWriter tx i h sig method w b x)
    (runtime : EqualCode x.mem) (images : DriverImages x.mem) :
    ∃ k, HashRequest x k := by
  have img := SigningSerial.driver writer.linked
  have safe : DisjointRead driverSP 152 btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size :=
    separate (by decide) (by decide +kernel) (by decide +kernel)
  have write : Span permissions.writable driverSP 152 := writable (by decide) (by decide)
  obtain ⟨top, g⟩ := writer.call.caller
  have guard : DataAccess permissions.readable (x.regs 27 + 16) 8 := by
    rw [g]
    exact ⟨by decide, readable (by decide)⟩
  have room : (readLE x.mem (x.regs 27 + 16) 8).toNat < (x.regs 2).toNat := by
    rw [top, g, writer.guard]
    decide
  obtain ⟨a, start, pc, sp, thread, cur, stop, mem⟩ :=
    driverStart img.1 img.2.1 safe write (by decide) top guard room
  rw [← writer.call.pc] at start
  rw [writer.call.link, writer.call.arg] at mem
  have keep : Framed x.mem a.mem driverSP 152 := by rw [mem]; exact driverSaved_frame _
  obtain ⟨d, fill, exit, stack, gor, zero⟩ :=
    driverFill (keep.mapped safe img.1) img.2.1 (safe.storeField 112 32 (by decide))
      (write.field 112 32 (by decide)) (by decide) cur stop
  rw [← pc] at fill
  rw [mem] at zero
  have frame : Framed x.mem d.mem driverSP 152 := by rw [zero]; exact driverStack_frame _
  have old : Core.Heap.Preserved live old 296 x.mem d.mem :=
    fun _ _ alive gap => frame _ _ (outside (by decide) (by decide) alive gap)
  have run := runtime.after old
  obtain ⟨k, call, target, link, top', gor', arg, out⟩ := driverAllocate
    (r := d.regs) (frame.mapped safe img.1) img.2.1 run.allocateJump.1 run.allocateJump.2.1
  rw [← exit] at call
  have methods := images.after old
  refine ⟨k, start.trans (fill.trans call), ?_, out.trans zero, out.symm ▸ methods, ?_⟩
  · refine ⟨target, link, top'.trans (stack.trans sp),
      gor'.trans (gor.trans (thread.trans g)), arg, ?_⟩
    rw [arg, out]
    have desc := methods.symbol 8 (base := btcdRV64ShaDigestTypeBase)
      (bytes := btcdRV64ShaDigestType) rfl
    exact ⟨run.allocate.1, run.allocate.2.1, desc.1, desc.2.1, methods.info.size⟩
  rw [out]
  exact (old _ _ (low (by decide))
    (separate (by decide) (by decide) (by decide))).trans writer.guard

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
