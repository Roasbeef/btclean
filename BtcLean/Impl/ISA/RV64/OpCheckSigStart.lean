import BtcLean.Impl.ISA.RV64.ExecuteCheckSigBase
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigLoop
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigSave
import BtcLean.Impl.ISA.RV64.OpCheckSigEntry
import BtcLean.Impl.ISA.RV64.OpCheckSigPaused
import BtcLean.Impl.ISA.RV64.RecordStarting

/-!
  # The RV64 CHECKSIG opcode calls the verifier constructor

  For a legacy script the opcode clears two objects in its frame and calls
  the constructor of the base verifier. This happens only for a signature
  that is not empty.

  Checked claims:
  * Every run after the pops reaches the constructor with the key, the
    signature and the engine in its argument registers.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.SigParse (Starting)
open BtcLean.Impl.ISA.Spend (flagWord flagWord_separator)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {S V E : Service} {a : StackArea} {c : Call}
  {flags : Script.Flags} {script sig key : List UInt8} {m : Memory} {spent : Nat} {s : State}

/-- From the end of the pops to the entry of the constructor. -/
theorem Entry.start (entry : Entry a.sp c sig.length s)
    (paused : Paused p H S V E a c flags script sig key spent m s.mem)
    (frame : Frame p H S V E a c script sig key) (filled : sig ≠ []) :
    CheckedArrives p s (fun t =>
      Starting btcdRV64NewBaseSigVerifierBase (btcdRV64OpcodeCheckSigBase + 1728)
        (a.callee 288 (a.depth - 288) 616) 288 c.thread c.vm c.slices key.length sig.length t ∧
      Paused p H S V E a c flags script sig key spent m t.mem) := by
  have held := frame.place.held
  have top := frame.top
  have lined := frame.place.aligned
  have opcode : (btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig) ∈ texts := .head _
  have ex := frame.code _ opcode
  have limit := frame.limit.1
  have some : 0 < sig.length := List.length_pos_of_ne_nil filled
  have read : Span p.readable a.sp 1104 := by
    simpa [word] using held.high (off := 0) (n := 1104) held.read (by omega)
  have write : Span p.writable a.sp 1104 := by
    simpa [word] using held.high (off := 0) (n := 1104) held.write (by omega)
  have room := write.1
  have apart (off : Nat) (fits : off + 288 ≤ 1104) :
      DisjointRead (a.sp + word off) 288 btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size :=
    held.apart (frame.text opcode) (by omega)
  have even (off : Nat) (h : off % 8 = 0) : (a.sp + word off).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  obtain ⟨t, path, tpc, tsp, tg, tvm, t0, t1, t2, t5, t6, tmem⟩ :=
    selectLegacyWith (r := s.regs) (vm := c.vm) (bits := flagWord flags)
      (paused.env.code _ opcode).2 ex entry.engine (paused.env.engine.mono fun _ h => h.read)
      lined.2.2 paused.env.legacy.1
      (by rw [show c.vm + 0 = c.vm from BitVec.add_zero _]; exact paused.env.flags.2)
      (flagWord_separator flags) paused.env.legacy.2 (by
        rw [entry.slice.2.1]
        intro nil
        have eq := congrArg BitVec.toNat nil
        rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at eq
        exact absurd eq (by change sig.length ≠ 0; omega))
  rw [← entry.pc] at path
  have tpaused : Paused p H S V E a c flags script sig key spent m t.mem := tmem ▸ paused
  obtain ⟨u, clear, upc, uregs, uframed⟩ := clearObject (sp := a.sp + word 432)
    (tpaused.env.code _ opcode).2 ex (.inl rfl) (apart 432 (by decide))
    (write.field 432 288 (by decide)) (even 432 (by decide)) tpc
    (by rw [t6, entry.stack, BitVec.add_assoc]; rfl) (by rw [t5, entry.stack]; rfl)
  have upaused := tpaused.write frame uframed (by decide) (by decide)
  obtain ⟨v, route, vpc, vregs, v5, v6, vmem⟩ := nextVerifier (r := u.regs) (vm := c.vm)
    (upaused.env.code _ opcode).2 ex (uregs.2.2.1.trans tvm)
    (uregs.1.trans (tsp.trans entry.stack))
    (Spend.rvSlot (upaused.env.engine.mono fun _ h => h.read) lined.2.2 (by decide) (by decide)
      (by decide)) upaused.env.legacy.1
  rw [show btcdRV64OpcodeCheckSigBase + 386 = u.pc from upc.symm] at route
  have vpaused : Paused p H S V E a c flags script sig key spent m v.mem := vmem ▸ upaused
  obtain ⟨w, again, wpc, wregs, wframed⟩ := clearObject (sp := a.sp + word 736)
    (vpaused.env.code _ opcode).2 ex (.inr rfl) (apart 736 (by decide))
    (write.field 736 288 (by decide)) (even 736 (by decide)) vpc
    (by rw [v6, BitVec.add_assoc]; rfl) v5
  have wpaused := vpaused.write frame wframed (by decide) (by decide)
  have regs := (uregs.trans vregs).trans wregs
  obtain ⟨r2, r27, r16, r10, r11, r12⟩ := regs
  have wtop : w.regs 2 = a.sp := r2.trans (tsp.trans entry.stack)
  obtain ⟨x, call, xpc, x1, x2, x27, x16, x10, x11, x12, x13, x14, x15, xmem⟩ :=
    callBaseVerifier (r := w.regs) (wpaused.env.code _ opcode).2 ex wtop
      (by simpa using read.field 0 1056 (by decide)) lined.1
  rw [show btcdRV64OpcodeCheckSigBase + 1712 = w.pc from wpc.symm] at call
  refine ⟨x, ((((path.trans clear).trans route).trans again).trans call), {
    pc := xpc
    link := x1
    stack := x2.trans (BitVec.sub_add_cancel _ _).symm
    passed := {
      goroutine := x27.trans (r27.trans (tg.trans entry.thread))
      engine := x16.trans (r16.trans tvm)
      keyAt := ⟨x10.trans wpaused.slots.keyAt.1, x11.trans wpaused.slots.keyAt.2.1,
        x12.trans wpaused.slots.keyAt.2.2⟩
      sigAt := ⟨x13.trans (r10.trans (t0.trans entry.slice.1)),
        x14.trans (r11.trans (t1.trans entry.slice.2.1)),
        x15.trans (r12.trans (t2.trans entry.slice.2.2))⟩ } }, xmem ▸ wpaused⟩

end BtcLean.Impl.ISA.RV64.OpCheckSig
