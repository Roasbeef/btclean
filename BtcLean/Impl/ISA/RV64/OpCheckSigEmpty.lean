import BtcLean.Impl.ISA.RV64.EncodingRun
import BtcLean.Impl.ISA.RV64.ExecuteEmptySignature
import BtcLean.Impl.ISA.RV64.OpCheckSigEntry
import BtcLean.Impl.ISA.RV64.OpCheckSigVerdict

/-!
  # The RV64 CHECKSIG opcode with an empty signature

  An empty signature is false without an error. The opcode still checks the
  encoding of the key, which consensus never rejects.

  Checked claims:
  * Every run after the pops of an empty signature reaches the push of false.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.SigParse (Asked keyEncoding_run)
open BtcLean.Impl.ISA.Spend (flagWord flagWord_separator)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {a : StackArea}
  {c : Call} {flags : Script.Flags} {script key : List UInt8} {m : Memory} {spent : Nat}
  {s : State}

/-- From the end of the pops to the push of false. -/
theorem Entry.empty (entry : Entry a.sp c 0 s)
    (paused : Paused p H S V E a c flags script [] key spent m s.mem)
    (frame : Frame p H S V E a c script [] key) :
    Served p lib (Verdict p H S V E a c flags script [] key false spent m) s := by
  have held := frame.place.held
  have deep := frame.deep
  have top := frame.top
  have lined := frame.place.aligned
  have opcode : (btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig) ∈ texts := .head _
  have ex := frame.code _ opcode
  have read : Span p.readable a.sp 1056 := by
    simpa [word] using held.high (off := 0) (n := 1056) held.read (by omega)
  have choose := selectEmptySignature (r := s.regs) (vm := c.vm) (bits := flagWord flags)
    (paused.env.code _ opcode).2 ex entry.engine (paused.env.engine.mono fun _ h => h.read)
    lined.2.2 paused.env.legacy.1
    (by rw [show c.vm + 0 = c.vm from BitVec.add_zero _]; exact paused.env.flags.2)
    (flagWord_separator flags) paused.env.legacy.2 entry.slice.2.1
  rw [← entry.pc] at choose
  refine Served.block choose fun t ⟨tpc, tsp, tg, tvm, tmem⟩ => ?_
  have tpaused : Paused p H S V E a c flags script [] key spent m t.mem := tmem ▸ paused
  have call := callEmptyEncoding (r := t.regs) (tpaused.env.code _ opcode).2 ex
    (tsp.trans entry.stack) read lined.1
  rw [← tpc] at call
  refine Served.block call fun u ⟨upc, usp, ug, ulink, u10, u11, u12, _, umem⟩ => ?_
  have upaused : Paused p H S V E a c flags script [] key spent m u.mem := umem ▸ tpaused
  have asked : Asked btcdRV64CheckPubKeyEncodingBase (a.callee 48 (a.depth - 48) 72) c.thread
      c.vm (btcdRV64OpcodeCheckSigBase + 2380) c.slices.key key.length u := {
    pc := upc
    link := ulink
    even := by decide
    stack := usp.trans (BitVec.sub_add_cancel _ _).symm
    goroutine := ug.trans (tg.trans entry.thread)
    engine := u10.trans tvm
    slice := ⟨u11.trans tpaused.slots.keyAt.1, u12.trans tpaused.slots.keyAt.2.1⟩ }
  refine (keyEncoding_run asked (upaused.env.toWorld.callee held (by omega) (by omega))
    (frame.place.callee (by omega) (by omega) (by decide)) (le_refl 72)).bind fun v done => ?_
  have back : (a.callee 48 (a.depth - 48) 72).sp + word 48 = a.sp := BitVec.sub_add_cancel _ _
  have last := upaused.call frame done.step (by omega) (by omega) fun i hi => by
    have link := done.link i hi
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← word, ← word, back] at link
  have pass := passEmptyEncoding (r := v.regs) (last.env.code _ opcode).2 ex done.outcome.1
  rw [← done.pc] at pass
  exact Served.block pass fun w ⟨wpc, wsp, wg, wmem⟩ => .done {
    site := .inr ⟨wpc, rfl, rfl⟩
    stack := wsp.trans (done.stack.trans back)
    thread := wg.trans done.thread
    paused := by rw [wmem]; exact last }

end BtcLean.Impl.ISA.RV64.OpCheckSig
