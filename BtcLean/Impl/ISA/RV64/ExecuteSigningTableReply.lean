import BtcLean.Impl.ISA.RV64.ExecuteSigningRequest
import BtcLean.Impl.ISA.WriterTable

/-!
  # The runtime writer assertion at the measured cache miss

  Checked claims:
  * The modeled branch spills the received words and returns a writer table.
  * It uses the loaded target and Write slot, with no cache publication.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

variable {scratch : Memory} {s d : State}

/-- The guarded assertion spills the descriptor and concrete type.
The runtime can use the entire private stack below its caller. -/
def writerSpills (scratch : Memory) (d : State) : Memory :=
  let m := storeLE 8 d.mem (d.regs 2 + 8) (d.regs 10)
  let m := storeLE 8 m (d.regs 2 + 16) (d.regs 11)
  fun x => if (x - 0x7000).toNat < (d.regs 2).toNat - 0x7000 then scratch x else m x

/-- The dynamic method table contains the interface requested at the
call and the method pointer read from the digest's hash interface. -/
def writerMemory (scratch : Memory) (d : State) (dst : Word) : Memory :=
  WriterTable.write (writerSpills scratch d) dst (readLE d.mem (d.regs 10 + 8) 8)
    (d.regs 11) (readLE d.mem (btcdRV64HashITabBase + 56) 8)

/-- The external runtime case is the successful digest-to-writer
assertion with no cache publication. Its private metadata is opaque.
The destination is a separate fresh allocation checked by the caller. -/
def writerReply (scratch : Memory) (d : State) (dst : Word) : Option Memory :=
  if d.pc = btcdRV64TypeAssertBase ∧ d.regs 1 = btcdRV64DoubleHashRawBase + 158 ∧
      (readLE d.mem (d.regs 27 + 16) 8).toNat < (d.regs 2).toNat ∧
      d.regs 10 = btcdRV64WriterAssertBase ∧ d.regs 11 = btcdRV64ShaDigestPointerTypeBase ∧
      readLE d.mem (d.regs 10) 8 = btcdRV64EmptyAssertCache ∧
      readLE d.mem btcdRV64EmptyAssertCache 8 = 0 ∧
      readLE d.mem (btcdRV64EmptyAssertCache + 8) 8 = 0 ∧
      readLE d.mem (d.regs 10 + 8) 8 = btcdRV64WriterTypeBase ∧
      readLE d.mem (d.regs 10 + 16) 1 = 1 ∧
      readLE d.mem (btcdRV64HashITabBase + 8) 8 = d.regs 11 ∧
      readLE d.mem (btcdRV64HashITabBase + 56) 8 = btcdRV64ShaWriteBase then
    some (writerMemory scratch d dst)
  else none

/-- The actual request, type words and guard satisfy this runtime
case for every choice of private scratch and destination. -/
theorem WriterRequest.reply (req : WriterRequest p s d)
    (types : WriterInfo d.mem btcdRV64ShaDigestPointerTypeBase btcdRV64WriterTypeBase
      btcdRV64HashITabBase btcdRV64WriterITabBase btcdRV64WriterAssertBase
      btcdRV64EmptyAssertCache btcdRV64ShaResetBase btcdRV64ShaSumBase btcdRV64ShaWriteBase)
    (guard : (readLE d.mem (d.regs 27 + 16) 8).toNat < (d.regs 2).toNat)
    (mask : readLE d.mem btcdRV64EmptyAssertCache 8 = 0)
    (empty : readLE d.mem (btcdRV64EmptyAssertCache + 8) 8 = 0)
    (scratch : Memory) (dst : Word) :
    writerReply scratch d dst = some (writerMemory scratch d dst) := by
  obtain ⟨arg, ptr⟩ := req.args
  refine ite_eq_left ⟨req.pc, req.link, guard, arg, ptr, ?_, mask, empty, ?_, ?_,
    types.concrete.trans ptr.symm, types.write⟩
  · rw [arg, types.cache]
  · rw [arg, types.target]
  rw [arg, types.canFail]

/-- The four installed words identify the same writer and concrete
digest, zero the dynamic table hash word and name the linked Write. -/
theorem WriterRequest.fields (req : WriterRequest p s d)
    (types : WriterInfo d.mem btcdRV64ShaDigestPointerTypeBase btcdRV64WriterTypeBase
      btcdRV64HashITabBase btcdRV64WriterITabBase btcdRV64WriterAssertBase
      btcdRV64EmptyAssertCache btcdRV64ShaResetBase btcdRV64ShaSumBase btcdRV64ShaWriteBase)
    (scratch : Memory) (dst : Word) :
    let heap := writerMemory scratch d dst
    readLE heap dst 8 = btcdRV64WriterTypeBase ∧
    readLE heap (dst + 8) 8 = btcdRV64ShaDigestPointerTypeBase ∧
    readLE heap (dst + 16) 8 = 0 ∧ readLE heap (dst + 24) 8 = btcdRV64ShaWriteBase := by
  dsimp only [writerMemory]
  rw [req.args.1, req.args.2, types.target, types.write]
  exact WriterTable.fields ..

end BtcLean.Impl.ISA.RV64.Execute
