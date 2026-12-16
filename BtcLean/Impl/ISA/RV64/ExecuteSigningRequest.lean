import BtcLean.Impl.ISA.RV64.ExecuteSigningLookup
import BtcLean.Impl.ISA.WriterInfo

/-!
  # The RV64 type assertion request

  Checked claims:
  * The empty cache and actual type records reach runtime.typeAssert.
  * The acquire and the call share one checked path and preserve memory.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

variable {s d : State}

/-- The first probe at the startup cache misses. The checked call uses
the original assertion descriptor and its concrete digest type. -/
structure WriterRequest (p : Permissions) (s d : State) : Prop where
  /-- The precise LR.D.AQ and the miss precede the actual call. -/
  miss : ∃ t, WriterMiss p s t ∧ CheckedTrace p t d
  /-- The target is the linked runtime entry. -/
  pc : d.pc = btcdRV64TypeAssertBase
  /-- The link identifies the driver's miss continuation. -/
  link : d.regs 1 = btcdRV64DoubleHashRawBase + 158
  /-- The stack and goroutine are unchanged. -/
  caller : d.regs 2 = s.regs 2 ∧ d.regs 27 = s.regs 27
  /-- The assertion and concrete type are passed in the first two arguments. -/
  args : d.regs 10 = btcdRV64WriterAssertBase ∧ d.regs 11 = btcdRV64ShaDigestPointerTypeBase
  /-- No byte has changed during the probe or the call. -/
  mem : d.mem = s.mem

/-- Both the lookup and the linked transfer form a single checked trace. -/
theorem WriterRequest.trace (req : WriterRequest p s d) : CheckedTrace p s d := by
  obtain ⟨_, miss, call⟩ := req.miss
  exact miss.trace.trans call

/-- The installed type information and the first empty key yield the
actual miss call, including the aligned snapshot read at +108. -/
theorem driverRequest
    (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw s.mem)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (jump : Mapped btcdRV64TypeAssertTrampolineBase btcdRV64TypeAssertTrampoline s.mem)
    (jumpEx : TextAccess p btcdRV64TypeAssertTrampolineBase btcdRV64TypeAssertTrampoline.size)
    (pc : s.pc = btcdRV64DoubleHashRawBase + 100)
    (desc : DataAccess p.readable btcdRV64WriterAssertBase 8)
    (info : DataAccess p.readable (btcdRV64HashITabBase + 16) 4)
    (base : DataAccess p.readable btcdRV64EmptyAssertCache 8)
    (slot : DataAccess p.readable (btcdRV64EmptyAssertCache + 8) 8)
    (types : WriterInfo s.mem btcdRV64ShaDigestPointerTypeBase btcdRV64WriterTypeBase
      btcdRV64HashITabBase btcdRV64WriterITabBase btcdRV64WriterAssertBase
      btcdRV64EmptyAssertCache btcdRV64ShaResetBase btcdRV64ShaSumBase btcdRV64ShaWriteBase)
    (mask : readLE s.mem btcdRV64EmptyAssertCache 8 = 0)
    (empty : readLE s.mem (btcdRV64EmptyAssertCache + 8) 8 = 0) :
    ∃ d, WriterRequest p s d ∧ CheckedTrace p s d := by
  obtain ⟨t, miss⟩ := driverLookup mapped ex pc desc info base slot types.cache types.hash
    mask empty
  obtain ⟨d, path, entry, link, arg, obj, top, gor, mem⟩ :=
    driverAssert (m := t.mem) (miss.mem.symm ▸ mapped) ex (miss.mem.symm ▸ jump) jumpEx miss.args.1
  rw [← miss.pc] at path
  have req : WriterRequest p s d :=
    ⟨⟨t, miss, path⟩, entry, link, ⟨top.trans miss.caller.1, gor.trans miss.caller.2⟩,
      ⟨arg.trans miss.args.2.1, obj.trans miss.args.2.2⟩, mem.trans miss.mem⟩
  exact ⟨d, req, req.trace⟩

end BtcLean.Impl.ISA.RV64.Execute
