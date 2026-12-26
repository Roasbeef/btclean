import BtcLean.Impl.ISA.X86.WireLend
import BtcLean.Impl.ISA.X86.WireLends
import BtcLean.Impl.ISA.X86.WireTagBlocks

/-!
  # binary.Write of an integer on x86-64

  The callback of calcSignatureHash uses binary.Write for the hash type, and the
  BIP341 signature hash also for the version of the transaction.

  Checked claims:
  * Every run with a uint32 or an int32 appends its four bytes to the writer and
    returns a nil error. The four-byte slice comes from the allocator and the
    caller sees no trace of it.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {n : Integer} {tab sink ptr : Word}
  {kind : Sink} {depth d : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8} {s : State}

/-- Every run of binary.Write with one of the integers appends its four bytes to
the writer and returns nil. -/
theorem tag_run {v : UInt32} (enter : GoEnter p H depth 56 Tag.here btcdAMD64BinaryWrite I start s)
    (loans : Loans p lib H d I start) (tags : Tags p I start)
    (tables : n.Loaded p I start)
    (serves : (Port.bare tab sink kind).Serves p lib H d I start)
    (deep : 432 ≤ depth ∧ 216 + d ≤ depth)
    (desk : Desk p H ⟨s.regs 4, depth, 56⟩ I (.bare tab sink kind) msg s.mem)
    (args : Tag.Args n.type.1 tab sink ptr s)
    (source : Source p H ⟨s.regs 4, depth, 56⟩ s.mem ptr 4)
    (value : (readLE s.mem ptr 4).truncate 32 = v.toBitVec)
    (short : kind.Fits (msg.length + 4)) (room : H.charge 4 + kind.fee ≤ H.room s.mem) :
    Served p lib (Wrote p H (.bare tab sink kind) 48 (H.charge 4 + kind.fee)
      (msg ++ Codec.encode v) s) s := by
  have user := loans.codes.1
  have code := tags.code (btcdAMD64BinaryWriteBase, btcdAMD64BinaryWrite) (by simp [tagTexts])
  have size := tags.code (btcdAMD64BinaryDataSizeBase, btcdAMD64BinaryDataSize)
    (by simp [tagTexts])
  have fast := tags.code (btcdAMD64BinaryFastBase, btcdAMD64BinaryFast) (by simp [tagTexts])
  have make := loans.outer (btcdAMD64MakeSliceBase, btcdAMD64MakeSlice) (by simp [lendTexts])
  obtain ⟨D, rfl⟩ : ∃ D, depth = 208 + D := ⟨depth - 208, by omega⟩
  have some' : 8 ≤ D := by omega
  have calls : 8 + d ≤ D := by omega
  have inner : 8 + 216 ≤ D := by omega
  obtain ⟨sp, down, run, bench, close⟩ := Bench.place (L := Tag.layout) (d := D) enter desk
    le_rfl (by decide)
  have base := bench.kept.frame
  have place := bench.desk.sink
  have source : Source p H ⟨sp, D, Tag.layout.top⟩ s.mem ptr 4 := down ▸ source.callee (k := 208)
    (d := D) (top := Tag.layout.top) enter.frame.held le_rfl (show 264 ≤ 208 + 56 by decide)
  have same {m heap : Memory} {l : Segwit.Fields} {cost : Nat}
      (k : Kept p H Tag.layout sp (s.regs 14) D I start m l cost heap)
      (source : Source p H ⟨sp, D, Tag.layout.top⟩ m ptr 4) :
      readLE heap ptr 4 = readLE m ptr 4 := by
    simpa using k.load source 0 4 (by decide)
  refine Served.block (Tag.measure bench.kept code user some' run args) fun t ⟨m, k, at_, t0⟩ => ?_
  have value := (congrArg (BitVec.truncate 32) (same k source)).trans value
  have source := k.source source
  have still := bench.steady k
  have bench := bench.turn k
  refine (size_run (at_.enter bench.kept.frame size (d := 0) (by omega) (by decide) (by decide))
    user size tables.1 tables.2.1 t0).bind fun u ⟨back, u0, u3, effect⟩ => ?_
  have k := bench.kept.called at_ some' effect (of_decide_eq_true rfl) (by decide)
  have value := (congrArg (BitVec.truncate 32) (same k source)).trans value
  have source := k.source source
  have still := (bench.steady k).trans still
  have bench := bench.turn k
  refine Served.block (Tag.alloc bench.kept code user some' (at_.back back) u0 u3)
    fun v' ⟨m, k, at_, v0, v3, v1⟩ => ?_
  have value := (congrArg (BitVec.truncate 32) (same k source)).trans value
  have source := k.source source
  have still := (bench.steady k).trans still
  have bench := bench.turn k
  have room : 0 + H.charge (GoElement.byte.width * 4) ≤ H.room m := by
    have := bench.effect.grown.room
    change 0 + H.charge 4 ≤ _
    omega
  refine bench.kept.slice loans.slices at_ make calls (by decide) loans.byte v0 v3 v1 le_rfl
    (by decide) room (of_decide_eq_true rfl) (by decide) fun x run k _ fresh => ?_
  have value := (congrArg (BitVec.truncate 32) (same k source)).trans value
  have source := k.source source
  have new := fresh.toNew.before bench.effect.grown
  have still := (bench.steady k).trans still
  have bench := (bench.turn k).weaken (more := H.charge 4)
    (by change _ + (0 + H.charge 4) ≤ _; omega)
  refine Served.block (Tag.fast bench.kept code user some' run rfl) fun y ⟨m, k, at_, args⟩ => ?_
  have value := (congrArg (BitVec.truncate 32) (same k source)).trans value
  have source := k.source source
  have new := new.after k.effect.grown
  have still := (bench.steady k).trans still
  have bench := bench.turn k
  have lent := bench.borrow new
    (fun r mem => (place.owned r (still ▸ mem)).miss new.free) base
  have own := lent.kept.entered at_ some'
  refine (fast_run (v := v) (at_.enter lent.kept.frame fast inner (by decide) (by decide)) tags
    tables le_rfl (lent.lend at_ inner (by decide)) (.head _) args
    (lent.kept.passes at_ inner (by decide) source)
    ((congrArg (BitVec.truncate 32) (same own source)).trans value)).bind
    fun z ⟨back, stored, wired⟩ => ?_
  have lent := lent.pass at_ some' wired (of_decide_eq_true rfl) (by decide)
  refine Served.block (Tag.send (w := .lent tab sink _ 4 kind) lent code user serves some'
    (at_.back back)) fun q ⟨at_, q0, q3, q1, q7⟩ => ?_
  have four : (Codec.encode v).length = 4 := encodeBitVecLE_length 4 _
  obtain ⟨part, apart⟩ := lent.source (.head _) (n := 4) le_rfl
  have cash := bench.room (more := kind.fee) (by omega)
  refine lent.write (w := .lent tab sink _ 4 kind) (input := Codec.encode v) serves at_ calls
    (by decide) q0 q3
    (by rw [q1, four]; rfl) (by rw [q7, four]; decide) (by rw [four]; exact part)
    (by rw [four]; exact apart) (stored_argument stored (by omega))
    (by rw [four]; exact short) (by omega) (by dsimp only; omega) (of_decide_eq_true rfl)
    (by decide) fun r run r3 lent => ?_
  have bench := bench.abandon new lent
  refine Served.block (Tag.leave (bench.forget (l' := [(208, 8, _)])
    (List.forall_mem_cons.mpr ⟨by field_mem, List.forall_mem_nil _⟩)).kept code user
    enter.canonical run r3) fun e ⟨run, e0, em⟩ => .done ?_
  have ⟨back, wired⟩ := close (em ▸ bench.weaken (more := H.charge 4 + kind.fee)
    (by dsimp only; omega)) run
  exact ⟨back, e0, wired⟩

end BtcLean.Impl.ISA.X86.Wire
