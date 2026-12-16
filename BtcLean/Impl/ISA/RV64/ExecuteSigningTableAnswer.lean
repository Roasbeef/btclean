import BtcLean.Impl.ISA.RV64.ExecuteSigningTableFrame

/-!
  # The RV64 cold-cache writer lookup

  Checked claims:
  * The measured call admits the explicit no-cache-update reply.
  * The argument spills, method table and unaffected reads are checked separately.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

variable {s : State}

/-- From the driver's initial probe, the same reached request admits
the modeled no-cache-update case for any private scratch. The caller
separates the three stack words from a 32-byte destination. Its freshness
and permissions remain obligations of the concrete allocation proof.
No runtime instructions are claimed after the assertion call. -/
theorem writerAnswer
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
    (empty : readLE s.mem (btcdRV64EmptyAssertCache + 8) 8 = 0)
    (guard : (readLE s.mem (s.regs 27 + 16) 8).toNat < (s.regs 2).toNat)
    (priv : DisjointRead 0x7000 ((s.regs 2).toNat - 0x7000) (s.regs 2) 24)
    (dst : Word) (fresh : DisjointRead dst 32 (s.regs 2) 24) :
    ∃ d, WriterRequest p s d ∧ CheckedTrace p s d ∧ ∀ scratch, ∃ heap,
      writerReply scratch d dst = some heap ∧
      readLE heap dst 8 = btcdRV64WriterTypeBase ∧
      readLE heap (dst + 8) 8 = btcdRV64ShaDigestPointerTypeBase ∧
      readLE heap (dst + 16) 8 = 0 ∧ readLE heap (dst + 24) 8 = btcdRV64ShaWriteBase ∧
      readLE heap (s.regs 2) 8 = readLE s.mem (s.regs 2) 8 ∧
      readLE heap (s.regs 2 + 8) 8 = btcdRV64WriterAssertBase ∧
      readLE heap (s.regs 2 + 16) 8 = btcdRV64ShaDigestPointerTypeBase ∧
      ∀ a n, DisjointRead 0x7000 ((s.regs 2).toNat - 0x7000) a n →
        DisjointRead (s.regs 2 + 8) 16 a n → DisjointRead dst 32 a n →
        readLE heap a n = readLE s.mem a n := by
  obtain ⟨d, req, path⟩ :=
    driverRequest mapped ex jump jumpEx pc desc info base slot types mask empty
  refine ⟨d, req, path, fun scratch => ?_⟩
  have info := req.mem.symm ▸ types
  have reply := req.reply info (by rw [req.mem, req.caller.1, req.caller.2]; exact guard)
    (by rw [req.mem]; exact mask) (by rw [req.mem]; exact empty) scratch dst
  obtain ⟨iface, concrete, cleared, method⟩ := req.fields info scratch dst
  have kept := writerMemory_slots (d := d) (scratch := scratch) (dst := dst)
    (by rw [req.caller.1]; exact priv) (by rw [req.caller.1]; exact fresh)
  rw [req.caller.1, req.mem, req.args.1, req.args.2] at kept
  refine ⟨_, reply, iface, concrete, cleared, method, kept.1, kept.2.1, kept.2.2, ?_⟩
  intro a n lower spills table
  rw [writerMemory_frame (by rw [req.caller.1]; exact lower)
    (by rw [req.caller.1]; exact spills) table, req.mem]

end BtcLean.Impl.ISA.RV64.Execute
