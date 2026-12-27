import BtcLean.Impl.ISA.X86.WireDefer
import BtcLean.Impl.ISA.X86.WireWrapBorrow

/-!
  # WriteTxOut and WriteOutPoint from entry to return on x86-64

  A wrapper gets a buffer, defers its return and runs the function that writes
  the record.

  Checked claims:
  * If every run of the inner function appends some bytes to its writer, then
    every run of the wrapper appends them too and returns a nil error. The caller
    sees no trace of the buffer, whether it came from the pool or from the
    allocator.
-/

namespace BtcLean.Impl.ISA.X86.Wire.Wrap

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Wire (Sink)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {here defer callee tab sink row : Word}
  {text back body : Array (BitVec 8)} {kind : Sink} {depth d fee : Nat} {I : Word → Prop}
  {start : Memory} {msg bytes : List UInt8} {s : State}

/-- Every run of a wrapper from its entry appends the bytes that the inner
function appends. -/
theorem wrap_run (blocks : Blocks here text defer callee)
    (sends : Defer.Sends defer back) (leaves : Defer.Leaves defer back)
    (near : (defer + 55).toNat < 2 ^ 47) (enter : GoEnter p H depth 40 here text I start s)
    (loans : Loans p lib H d I start) (code : Linked p I start (here, text))
    (last : Linked p I start (defer, back)) (main : Linked p I start (callee, body))
    (deep : 376 + d ≤ depth)
    (desk : Desk p H ⟨s.regs 4, depth, 40⟩ I (.bare tab sink kind) msg s.mem)
    (args : Args row tab sink s) (room : H.charge 8 + fee ≤ H.room s.mem)
    (runs : ∀ b u, GoEnter p H (208 + d) 64 callee body I start u →
      Desk p H ⟨u.regs 4, 208 + d, 64⟩ I (.lent tab sink b 8 kind) msg u.mem →
      Row (.lent tab sink b 8 kind) b row u → fee ≤ H.room u.mem →
      Served p lib (Wrote p H (.lent tab sink b 8 kind) 56 fee (msg ++ bytes) u) u) :
    Served p lib (Wrote p H (.bare tab sink kind) 32 (H.charge 8 + fee) (msg ++ bytes) s) s := by
  have user := loans.codes.1
  have send := loans.outer (btcdAMD64SelectSendBase, btcdAMD64SelectSend) (by simp [lendTexts])
  have some' : 8 ≤ 216 + d := by omega
  have calls : 8 + (208 + d) ≤ 216 + d := by omega
  obtain ⟨sp, run, bench, close⟩ := Bench.seat (L := layout) (d := 216 + d) enter desk
    (show 160 + (216 + d) ≤ depth by omega) (by decide)
  have base := bench.kept.frame
  have place := bench.desk.sink
  refine (borrow_run blocks bench run loans code (by omega) args (by omega)).bind
    fun t ⟨b, run, t2, t11, new, same, bench⟩ => ?_
  refine Served.block (blocks.store bench.kept code user run t2 t11)
    fun u ⟨run, u2, u11, k⟩ => ?_
  have new := new.after k.effect.grown
  have same := (bench.steady k).trans same
  have bench := bench.turn k
  refine Served.block (blocks.arm bench.kept code user run u2 u11 loans.cell)
    fun v ⟨run, v2, v11, k⟩ => ?_
  have new := new.after k.effect.grown
  have same := (bench.steady k).trans same
  have bench := bench.turn k
  have lent := bench.borrow new (fun r mem => (place.owned r (same ▸ mem)).miss new.free) base
  refine Served.block (blocks.body (w := .lent tab sink b 8 kind) lent.kept code user some' run v2
    v11) fun w ⟨at_, args⟩ => ?_
  refine (runs b w (at_.enter lent.kept.frame main calls (by decide) (blocks.ret (by decide)))
    (lent.lend at_ calls (by decide)) args
    ((bench.room (by omega)).trans (at_.room lent.kept.frame some'))).bind
    fun x wrote => ?_
  have lent := lent.nest at_ some' wrote (of_decide_eq_true rfl) (by decide)
  refine Served.block (blocks.settle user lent.kept code some' (at_.back wrote.1) wrote.2.1)
    fun y ⟨m, k, at_, y2⟩ => ?_
  have lent := lent.turn k
  have own := lent.desk.objects _ (.head _)
  have inner := lent.kept.entered at_ some'
  have field (q) (mem) := inner.holds q mem
  refine (defer_run sends leaves near
    (at_.enter lent.kept.frame last calls (by decide) (blocks.ret (by decide))) user loans.pool
    (by omega) last send (loans.cell.mono fun _ h => h.2)
    (by rw [y2]; exact inner.lot at_ calls (by decide) (by decide))
    (by
      rw [y2]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [BitVec.add_assoc]
      · exact field (88, 8, _) (by field_mem)
      · exact field (96, 8, _) (by field_mem)
      · exact field (104, 8, 8) (by field_mem)
      exact field (112, 8, 8) (by field_mem))
    (at_.owned lent.kept.frame calls (by decide) own)).bind fun z ⟨ret, gift⟩ => ?_
  have gift := at_.gift lent.kept.frame some' gift (qs := []) fun _ mem => by cases mem
  have bench := bench.restore new lent gift
  refine Served.block (blocks.leave (bench.forget (l' := [(64, 8, 0), (160, 8, _)]) (by
    refine List.forall_mem_cons.mpr ⟨by field_mem, List.forall_mem_cons.mpr
      ⟨by field_mem, List.forall_mem_nil _⟩⟩)).kept code user enter.canonical (at_.back ret))
    fun q ⟨run, q0, qm⟩ => .done (close (qm ▸ bench.weaken (by omega)) run q0)

end BtcLean.Impl.ISA.X86.Wire.Wrap
