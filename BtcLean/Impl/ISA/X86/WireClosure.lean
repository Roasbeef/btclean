import BtcLean.Impl.ISA.X86.HashDriverRun
import BtcLean.Impl.ISA.X86.WireClosureBlocks

/-!
  # The callback of calcSignatureHash on x86-64

  DoubleHashRaw calls this closure with the digest as an io.Writer. The closure
  captures the edited transaction and the hash type.

  Checked claims:
  * Every run appends the stripped serialization of the transaction and the four
    bytes of the hash type to the digest. The driver of the double hash asks for
    exactly this property.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {tab digest tx c : Word}
  {depth d fee : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8} {s : State}

/-- Every run of the closure from its entry appends the message of the sighash
to the digest and returns nil. -/
theorem closure_run {mode : UInt32}
    (enter : GoEnter p H depth 24 Closure.here btcdAMD64CalcSignatureHashFunc I start s)
    (needs : Lends p lib H d fee I start) (tags : Tags p I start) (deep : 576 + d ≤ depth)
    (desk : Desk p H ⟨s.regs 4, depth, 24⟩ I (.bare tab digest) msg s.mem)
    (table : s.regs 0 = tab) (object : s.regs 3 = digest) (closure : s.regs 2 = c)
    (whole : Tx p I start tx) (record : Span (fun x => p.readable x ∧ I x) c 20)
    (captured : Closure.Captured start c tx mode.toBitVec) (short : msg.length < 2 ^ 59)
    (room : H.charge 8 + H.charge 4 ≤ H.room s.mem) :
    Served p lib (Wrote p H (.bare tab digest) 16 (H.charge 8 + H.charge 4)
      (msg ++ Codec.encode (TxRead.body start tx) ++ Codec.encode mode) s) s := by
  have user := needs.user
  have code := tags.code (btcdAMD64CalcSignatureHashFuncBase, btcdAMD64CalcSignatureHashFunc)
    (by simp [tagTexts])
  have write := tags.code (btcdAMD64BinaryWriteBase, btcdAMD64BinaryWrite) (by simp [tagTexts])
  have main := needs.outer (btcdAMD64TxEncodeBase, btcdAMD64TxEncode) (by simp [lendTexts])
  have some' : 8 ≤ 512 + d := by omega
  have calls : 8 + (504 + d) ≤ 512 + d := by omega
  obtain ⟨sp, run, bench, close⟩ := Bench.seat (L := Closure.layout) (d := 512 + d) enter desk
    (show 64 + (512 + d) ≤ depth by omega) (by decide)
  refine Served.block (Closure.encode bench.kept code user some' run table object closure record
    captured) fun t ⟨m, k, at_, args⟩ => ?_
  have bench := bench.turn k
  refine (encode_run (at_.enter bench.kept.frame main calls (by decide) (by decide)) needs le_rfl
    (bench.lend at_ calls (by decide)) args whole short
    (by have := bench.effect.grown.room
        have := (at_.hidden bench.kept.frame some').grown.room
        omega)).bind fun u wrote => ?_
  have bench := bench.nest at_ some' wrote (of_decide_eq_true rfl) (by decide)
  refine Served.block (Closure.tag bench.kept code user some' (at_.back wrote.1) wrote.2.1)
    fun v ⟨m, k, at_, args⟩ => ?_
  have bench := bench.turn k
  have inner := bench.kept.entered at_ some'
  refine (tag_run (v := readLE v.mem _ 4) (d := d) (at_.enter bench.kept.frame write calls
    (by decide) (by decide)) needs.loans tags tags.unsigned (needs.toNeeds.serves rfl) (by omega)
    (bench.lend at_ calls (by decide)) args
    (inner.lot at_ calls (by decide) (by decide)) rfl ?_ ?_).bind fun w wrote => ?_
  · have := whole.short
    rw [List.length_append]
    change _ + 4 < 2 ^ 61
    omega
  · have := bench.effect.grown.room
    have := (at_.hidden bench.kept.frame some').grown.room
    change H.charge 4 + 0 ≤ _
    omega
  rw [Wire.Integer.encode_word (x := mode) rfl ((congrArg (BitVec.truncate 32)
    (inner.holds (52, 4, _) (by field_mem))).trans (by simp))] at wrote
  have bench := bench.nest at_ some' wrote (of_decide_eq_true rfl) (by decide)
  refine Served.block (Closure.leave (bench.forget (l' := [(64, 8, _)])
    (List.forall_mem_cons.mpr ⟨by field_mem, List.forall_mem_nil _⟩)).kept code user
    enter.canonical (at_.back wrote.1) wrote.2.1) fun x ⟨run, x0, xm⟩ =>
      .done (close (xm ▸ bench.weaken ?_) run x0)
  change 0 + 0 + H.charge 8 + 0 + (H.charge 4 + 0) ≤ _
  omega

/-- The closure is a serializer for the driver of the double hash. -/
theorem closure_serializes {mode : UInt32} (needs : Lends p lib H d fee I start)
    (tags : Tags p I start) (deep : 576 + d ≤ depth) (whole : Tx p I start tx)
    (record : Span (fun x => p.readable x ∧ I x) c 20)
    (captured : Closure.Captured start c tx mode.toBitVec) :
    HashDriver.Serializes p lib H depth (H.charge 8 + H.charge 4) I start
      btcdAMD64CalcSignatureHashFuncBase c
      (Codec.encode (TxRead.body start tx) ++ Codec.encode mode) := by
  intro s run closure canonical frame table _ sink room
  have code := tags.code (btcdAMD64CalcSignatureHashFuncBase, btcdAMD64CalcSignatureHashFunc)
    (by simp [tagTexts])
  exact (closure_run (msg := []) ⟨run, code.now frame, canonical, frame⟩ needs tags deep
    ⟨table, sink, nofun, nofun⟩ rfl rfl closure whole record captured (by decide) room).bind
    fun t done => .done ⟨done.1, done.2.2⟩

end BtcLean.Impl.ISA.X86.Wire
